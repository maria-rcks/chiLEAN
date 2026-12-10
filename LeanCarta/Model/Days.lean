import LeanCarta.Kernel.Search
import LeanCarta.Const.CapituloI
import LeanCarta.Const.CapituloII
import LeanCarta.Const.CapituloIII
import LeanCarta.Const.CapituloIV
import LeanCarta.Const.CapituloV
import LeanCarta.Const.CapituloXI
import LeanCarta.Const.CapituloXV
/-!
# Every day since 1980, checked at once

A question put to a constitutional provision on every day since 11 August 1980
(DL 3.464) defines a timeline ribbon: on from one reform, off from another.
Because an article's words can only change on the day of a dated edit, the
entire timeline is settled by checking the start day and each distinct edit day.

`Article.follows` performs that check in Lean's kernel, and `Article.follows_sound`
proves the ribbon exact for every day `d ≥ s`. To keep large multi-reform articles
such as Article 19 (28 KB, 82 edits across 17 dates) fast inside the kernel, we
deduplicate edit dates (`uniqDays`) and prove a chunked linear-shift scanner
(`Text.fastContains`) equivalent to `Text.contains`.
-/

namespace Carta

/-- On or off on day `d`, flipping state at each date listed in `ends`. -/
def lit (ends : List Day) (d : Day) : Bool :=
  ends.foldr (fun p b => xor (Nat.ble p d) b) false

/-- Distinct edit dates in a list of edits. -/
def uniqDays : List Edit → List Day
  | [] => []
  | e :: es =>
    let ds := uniqDays es
    bif ds.any (fun d => Nat.beq d e.day) then ds else e.day :: ds

theorem mem_uniqDays {e : Edit} {es : List Edit} (h : e ∈ es) : e.day ∈ uniqDays es := by
  induction es with
  | nil => cases h
  | cons x xs ih =>
    simp only [uniqDays]
    rcases List.mem_cons.mp h with rfl | h'
    · cases hb : (uniqDays xs).any (fun d => Nat.beq d e.day) with
      | true =>
        simp only [Bool.cond_true]
        obtain ⟨d, hd, heq⟩ := List.any_eq_true.mp hb
        have hde : d = e.day := Nat.eq_of_beq_eq_true heq
        exact hde ▸ hd
      | false =>
        simp only [Bool.cond_false]
        simp
    · have ih' := ih h'
      cases (uniqDays xs).any (fun d => Nat.beq d x.day) with
      | true => exact ih'
      | false => exact List.mem_cons_of_mem _ ih'

/-- Check that `P (a.on d)` matches `lit ends d` on `s` and on every edit date of `a`,
and that every future flip in `ends` occurs on an actual edit date of `a`. -/
def Article.follows (a : Article) (s : Day) (ends : List Day) (P : Option Text → Bool) : Bool :=
  (P (a.on s) == lit ends s)
    && (uniqDays a.edits).all (fun day => Nat.blt day s || (P (a.on day) == lit ends day))
    && ends.all (fun p => Nat.ble p s || a.edits.any (fun e => Nat.beq e.day p))

theorem lit_congr {x d : Nat} : ∀ {ends : List Day},
    (∀ p ∈ ends, (p ≤ d ↔ p ≤ x)) → lit ends d = lit ends x
  | [], _ => rfl
  | p :: ps, h => by
    have ih := lit_congr (ends := ps) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp : Nat.ble p d = Nat.ble p x := by
      rw [Bool.eq_iff_iff, Nat.ble_eq, Nat.ble_eq]
      exact h p (by simp)
    simp only [lit, List.foldr_cons] at ih ⊢
    rw [ih, hp]

/-- If `a.follows s ends P = true`, then `P (a.on d) = lit ends d` for every day `d ≥ s`. -/
theorem Article.follows_sound {a : Article} {s d : Nat} {ends : List Day} {P : Option Text → Bool}
    (h : a.follows s ends P = true) (hd : s ≤ d) : P (a.on d) = lit ends d := by
  unfold follows at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h0, he⟩, hp⟩ := h
  obtain ⟨x, hx, h1, h2, h3⟩ := last_edit_before d a.edits s hd
  have e : a.on d = a.on x := by
    have : a.upTo d = a.upTo x := by
      unfold upTo
      apply List.filter_congr
      intro f hf
      rw [Bool.eq_iff_iff]
      exact ⟨fun k => Nat.ble_eq_true_of_le (h3 f hf (Nat.le_of_ble_eq_true k)),
             fun k => Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true k) h2)⟩
    unfold on; rw [this]
  have l : lit ends d = lit ends x := by
    apply lit_congr
    intro p hm
    refine ⟨fun k => ?_, fun k => Nat.le_trans k h2⟩
    have := List.all_eq_true.mp hp p hm
    rw [Bool.or_eq_true] at this
    rcases this with c | c
    · exact Nat.le_trans (Nat.le_of_ble_eq_true c) h1
    · obtain ⟨f, hf, r⟩ := List.any_eq_true.mp c
      have r' : f.day = p := Nat.eq_of_beq_eq_true r
      exact r' ▸ h3 f hf (r' ▸ k)
  rw [e, l]
  rcases hx with r | ⟨f, hf, r⟩
  · rw [r]; exact eq_of_beq h0
  · have := List.all_eq_true.mp he f.day (mem_uniqDays hf)
    rw [Bool.or_eq_true] at this
    rcases this with k | k
    · have k' : f.day < s := Nat.le_of_ble_eq_true k
      exact absurd (r ▸ h1) (Nat.not_le_of_lt k')
    · rw [r]; exact eq_of_beq k

/-! ## Kernel-fast substring scanner

Proved bit-for-bit equivalent to `Text.contains`, so every theorem statement uses
`Article.speaks` directly while kernel reduction avoids recomputing `256 ^ i`. -/

namespace FastScan

def scanSmall (qCode modQ : Nat) : Nat → Nat → Bool
  | 0, c => Nat.beq (c % modQ) qCode
  | k + 1, c => Nat.beq (c % modQ) qCode || scanSmall qCode modQ k (c / 256)

theorem scanSmall_iff (qCode modQ : Nat) : ∀ k c,
    scanSmall qCode modQ k c = true ↔ ∃ j, j ≤ k ∧ Nat.beq (c / 256 ^ j % modQ) qCode = true
  | 0, c => by
    simp only [scanSmall]
    constructor
    · intro h
      refine ⟨0, Nat.le_refl _, ?_⟩
      simp only [Nat.pow_zero, Nat.div_one]
      exact h
    · rintro ⟨j, hj, h⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [Nat.pow_zero, Nat.div_one] at h
      exact h
  | k + 1, c => by
    simp only [scanSmall, Bool.or_eq_true, scanSmall_iff qCode modQ k (c / 256)]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · refine ⟨0, Nat.zero_le _, ?_⟩
        simp only [Nat.pow_zero, Nat.div_one]
        exact h
      · refine ⟨j + 1, by omega, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (256 ^ j) 256, ← Nat.div_div_eq_div_mul]
        exact h
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero =>
        simp only [Nat.pow_zero, Nat.div_one] at h
        exact Or.inl h
      | succ j' =>
        refine Or.inr ⟨j', by omega, ?_⟩
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm 256 (256 ^ j'), ← Nat.pow_succ]
        exact h

def shift128 : Nat := 256 ^ 128

theorem mod_chunk_div_mod (c qLen j : Nat) (hj : j ≤ 128) :
    (c % 256 ^ (128 + qLen)) / 256 ^ j % 256 ^ qLen = c / 256 ^ j % 256 ^ qLen := by
  have hp : 0 < 256 ^ j := Nat.pow_pos (by decide)
  have h1 : 128 + qLen = j + (qLen + (128 - j)) := by omega
  have hpow : 256 ^ (128 + qLen) = 256 ^ j * (256 ^ qLen * 256 ^ (128 - j)) := by
    rw [h1, Nat.pow_add, Nat.pow_add]
  have hdiv : c = c % 256 ^ (128 + qLen) +
      256 ^ j * (256 ^ qLen * (256 ^ (128 - j) * (c / 256 ^ (128 + qLen)))) := by
    have h0 := (Nat.mod_add_div c (256 ^ (128 + qLen))).symm
    have hmul : 256 ^ (128 + qLen) * (c / 256 ^ (128 + qLen)) =
        256 ^ j * (256 ^ qLen * (256 ^ (128 - j) * (c / 256 ^ (128 + qLen)))) := by
      rw [hpow, Nat.mul_assoc, Nat.mul_assoc]
    rw [← hmul]; exact h0
  have hstep : c / 256 ^ j = (c % 256 ^ (128 + qLen)) / 256 ^ j +
      256 ^ qLen * (256 ^ (128 - j) * (c / 256 ^ (128 + qLen))) := by
    calc c / 256 ^ j
        = (c % 256 ^ (128 + qLen) +
            256 ^ j * (256 ^ qLen * (256 ^ (128 - j) * (c / 256 ^ (128 + qLen))))) / 256 ^ j :=
          congrArg (· / 256 ^ j) hdiv
      _ = (c % 256 ^ (128 + qLen)) / 256 ^ j +
            256 ^ qLen * (256 ^ (128 - j) * (c / 256 ^ (128 + qLen))) :=
          Nat.add_mul_div_left _ _ hp
  rw [hstep, Nat.add_mul_mod_self_left]

def scanChunks (qCode modQ chunkMod rem : Nat) : Nat → Nat → Bool
  | 0, c => scanSmall qCode modQ rem (c % chunkMod)
  | n + 1, c =>
    scanSmall qCode modQ 127 (c % chunkMod) || scanChunks qCode modQ chunkMod rem n (c / shift128)

theorem scanChunks_iff (qLen qCode rem : Nat) (hrem : rem ≤ 127) : ∀ n c,
    scanChunks qCode (256 ^ qLen) (256 ^ (128 + qLen)) rem n c = true ↔
      ∃ j, j ≤ 128 * n + rem ∧ Nat.beq (c / 256 ^ j % 256 ^ qLen) qCode = true
  | 0, c => by
    simp only [scanChunks, scanSmall_iff, Nat.mul_zero, Nat.zero_add]
    constructor
    · rintro ⟨j, hj, hq⟩
      rw [mod_chunk_div_mod c qLen j (by omega)] at hq
      exact ⟨j, hj, hq⟩
    · rintro ⟨j, hj, hq⟩
      refine ⟨j, hj, ?_⟩
      rw [mod_chunk_div_mod c qLen j (by omega)]
      exact hq
  | n + 1, c => by
    simp only [scanChunks, Bool.or_eq_true, scanSmall_iff,
      scanChunks_iff qLen qCode rem hrem n (c / shift128)]
    constructor
    · rintro (⟨j, hj, hq⟩ | ⟨j, hj, hq⟩)
      · rw [mod_chunk_div_mod c qLen j (by omega)] at hq
        exact ⟨j, by omega, hq⟩
      · refine ⟨128 + j, by omega, ?_⟩
        rw [shift128] at hq
        rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
        exact hq
    · rintro ⟨j, hj, hq⟩
      by_cases hlt : j ≤ 127
      · refine Or.inl ⟨j, hlt, ?_⟩
        rw [mod_chunk_div_mod c qLen j (by omega)]
        exact hq
      · refine Or.inr ⟨j - 128, by omega, ?_⟩
        have hsum : 128 + (j - 128) = j := by omega
        rw [shift128, Nat.div_div_eq_div_mul, ← Nat.pow_add, hsum]
        exact hq

end FastScan

/-- Chunked linear-shift substring search, proved equal to `Text.contains`. -/
def Text.fastContains (t q : Text) : Bool :=
  bif Nat.ble q.len t.len then
    FastScan.scanChunks q.code (256 ^ q.len) (256 ^ (128 + q.len))
      ((t.len - q.len) % 128) ((t.len - q.len) / 128) t.code
  else false

theorem Text.fastContains_eq (t q : Text) : t.fastContains q = t.contains q := by
  rw [Bool.eq_iff_iff, Text.contains_iff]
  unfold fastContains
  cases hb : Nat.ble q.len t.len with
  | false =>
    simp only [Bool.cond_false]
    constructor
    · intro h; cases h
    · rintro ⟨i, hi⟩
      simp only [has, Bool.and_eq_true] at hi
      have h1 := Nat.le_of_ble_eq_true hi.1
      have h2 : ¬ q.len ≤ t.len := by
        intro hle
        rw [Nat.ble_eq_true_of_le hle] at hb
        cases hb
      omega
  | true =>
    have hle : q.len ≤ t.len := Nat.le_of_ble_eq_true hb
    have hrem : (t.len - q.len) % 128 ≤ 127 := by omega
    have hdm : 128 * ((t.len - q.len) / 128) + (t.len - q.len) % 128 = t.len - q.len := by omega
    simp only [Bool.cond_true]
    rw [FastScan.scanChunks_iff q.len q.code ((t.len - q.len) % 128) hrem ((t.len - q.len) / 128) t.code, hdm]
    constructor
    · rintro ⟨j, hj, hq⟩
      refine ⟨j, ?_⟩
      simp only [has, Bool.and_eq_true]
      exact ⟨Nat.ble_eq_true_of_le (by omega), hq⟩
    · rintro ⟨i, hi⟩
      simp only [has, Bool.and_eq_true] at hi
      have h1 := Nat.le_of_ble_eq_true hi.1
      exact ⟨i, by omega, hi.2⟩

def fastHears : Option Text → Text → Bool
  | some t, q => t.fastContains q
  | none, _ => false

theorem fastHears_eq (t : Option Text) (q : Text) : fastHears t q = hears t q := by
  cases t with
  | none => rfl
  | some u => exact Text.fastContains_eq u q

theorem Article.follows_speaks {a : Article} {s d : Nat} {ends : List Day} {q : Text}
    (h : a.follows s ends (fun t => fastHears t q) = true) (hd : s ≤ d) :
    a.speaks d q = lit ends d := by
  have h1 := Article.follows_sound h hd
  rw [fastHears_eq] at h1
  exact h1

namespace Days

variable {d : Nat}

/-! ## Translating ribbons into plain date intervals -/

/-- A one-endpoint ribbon `[p]` is on from `p` onward. -/
theorem lit_one {p : Nat} : lit [p] d = true ↔ p ≤ d := by simp [lit]

/-- A two-endpoint ribbon `[p, q]` (`p ≤ q`) is on for `[p, q)`. -/
theorem lit_two {p q : Nat} (h : p ≤ q) : lit [p, q] d = true ↔ p ≤ d ∧ d < q := by
  have e : lit [p, q] d = xor (Nat.ble p d) (xor (Nat.ble q d) false) := rfl
  rw [e]
  cases h1 : Nat.ble p d <;> cases h2 : Nat.ble q d <;>
    simp only [← Bool.not_eq_true, Nat.ble_eq] at h1 h2 <;> simp <;> omega

/-- A three-endpoint ribbon `[p, q, r]` (`p ≤ q ≤ r`) is on for `[p, q)` and again from `r` onward. -/
theorem lit_three {p q r : Nat} (hpq : p ≤ q) (hqr : q ≤ r) :
    lit [p, q, r] d = true ↔ (p ≤ d ∧ d < q) ∨ r ≤ d := by
  have e : lit [p, q, r] d = xor (Nat.ble p d) (xor (Nat.ble q d) (xor (Nat.ble r d) false)) := rfl
  rw [e]
  cases h1 : Nat.ble p d with
  | false =>
    simp only [← Bool.not_eq_true, Nat.ble_eq] at h1
    cases h2 : Nat.ble q d with
    | false =>
      simp only [← Bool.not_eq_true, Nat.ble_eq] at h2
      cases h3 : Nat.ble r d with
      | false =>
        simp only [← Bool.not_eq_true, Nat.ble_eq] at h3
        exact ⟨fun h => by simp at h, fun h => by rcases h with ⟨_, _⟩ | _ <;> omega⟩
      | true =>
        simp only [Nat.ble_eq] at h3; omega
    | true =>
      simp only [Nat.ble_eq] at h2; omega
  | true =>
    simp only [Nat.ble_eq] at h1
    cases h2 : Nat.ble q d with
    | false =>
      simp only [← Bool.not_eq_true, Nat.ble_eq] at h2
      cases h3 : Nat.ble r d with
      | false =>
        simp only [← Bool.not_eq_true, Nat.ble_eq] at h3
        exact ⟨fun _ => Or.inl ⟨h1, by omega⟩, fun _ => rfl⟩
      | true =>
        simp only [Nat.ble_eq] at h3; omega
    | true =>
      simp only [Nat.ble_eq] at h2
      cases h3 : Nat.ble r d with
      | false =>
        simp only [← Bool.not_eq_true, Nat.ble_eq] at h3
        exact ⟨fun h => by simp at h, fun h => by rcases h with ⟨_, _⟩ | _ <;> omega⟩
      | true =>
        simp only [Nat.ble_eq] at h3
        exact ⟨fun _ => Or.inr h3, fun _ => rfl⟩

/-! ## Universal day-range theorems (`∀ d ≥ 19800811`) -/

/-- 1. Article 8 banned doctrines founded on class struggle (`lucha de clases`) from 1980 until Ley 18.825 (17 August 1989). -/
theorem class_struggle_ban (h : 19800811 ≤ d) :
    a8.speaks d law!"lucha de clases" = lit [19800811, 19890817] d :=
  Article.follows_speaks (by decide +kernel) h

/-- 2. Article 8 stood empty from 17 August 1989 until 26 August 2005 (16 years). -/
theorem a8_vacant (h : 19800811 ≤ d) :
    (a8.on d).isNone = lit [19890817, 20050826] d :=
  Article.follows_sound (P := Option.isNone) (by decide +kernel) h

/-- 3. Article 8 enshrined the principle of probity (`principio de probidad`) starting on 26 August 2005 (Ley 20.050). -/
theorem probity_principle (h : 19800811 ≤ d) :
    a8.speaks d law!"principio de probidad" = lit [20050826] d :=
  Article.follows_speaks (by decide +kernel) h

/-- 4. Article 1 opened with "Los hombres nacen libres" from 1980 until Ley 19.611 (16 June 1999). -/
theorem men_born_free (h : 19800811 ≤ d) :
    a1.speaks d law!"Los hombres nacen libres" = lit [19800811, 19990616] d :=
  Article.follows_speaks (by decide +kernel) h

/-- 5. Article 1 opened with "Las personas nacen libres" from 16 June 1999 onward. -/
theorem persons_born_free (h : 19800811 ≤ d) :
    a1.speaks d law!"Las personas nacen libres" = lit [19990616] d :=
  Article.follows_speaks (by decide +kernel) h

/-- 6. Article 5 incorporated ratified international human-rights treaties on 17 August 1989 (Ley 18.825). -/
theorem human_rights_treaties (h : 19800811 ≤ d) :
    a5.speaks d law!"tratados internacionales ratificados por Chile" = lit [19890817] d :=
  Article.follows_speaks (by decide +kernel) h

/-- 7. Article 15 made voting compulsory (`obligatorio`) in 1980, voluntary on 4 April 2009 (Ley 20.337),
and compulsory again on 4 January 2023 (Ley 21.524). -/
theorem compulsory_vote (h : 19800811 ≤ d) :
    a15.speaks d law!"obligatorio" = lit [19800811, 20090404, 20230104] d :=
  Article.follows_speaks (by decide +kernel) h

/-- Plain date-interval characterization of compulsory voting using `lit_three`. -/
theorem compulsory_vote_iff (h : 19800811 ≤ d) :
    a15.speaks d law!"obligatorio" = true ↔ (19800811 ≤ d ∧ d < 20090404) ∨ 20230104 ≤ d := by
  rw [compulsory_vote h, lit_three (by decide) (by decide)]

/-- 8. Article 25 set an 8-year presidential term from 1980 until Ley 19.295 (4 March 1994). -/
theorem term_eight_years (h : 19800811 ≤ d) :
    a25.speaks d law!"ocho años" = lit [19800811, 19940304] d :=
  Article.follows_speaks (by decide +kernel) h

/-- 9. Article 25 set a 6-year presidential term from 4 March 1994 until Ley 20.050 (26 August 2005). -/
theorem term_six_years (h : 19800811 ≤ d) :
    a25.speaks d law!"seis años" = lit [19940304, 20050826] d :=
  Article.follows_speaks (by decide +kernel) h

/-- 10. Article 25 set a 4-year presidential term from 26 August 2005 onward. -/
theorem term_four_years (h : 19800811 ≤ d) :
    a25.speaks d law!"cuatro años" = lit [20050826] d :=
  Article.follows_speaks (by decide +kernel) h

/-- Exact partition of every day since 1980 across the 8-, 6-, and 4-year presidential terms. -/
theorem presidential_term_partition (h : 19800811 ≤ d) :
    (a25.speaks d law!"ocho años" = true ↔ d < 19940304) ∧
    (a25.speaks d law!"seis años" = true ↔ 19940304 ≤ d ∧ d < 20050826) ∧
    (a25.speaks d law!"cuatro años" = true ↔ 20050826 ≤ d) := by
  rw [term_eight_years h, term_six_years h, term_four_years h,
    lit_two (by decide), lit_two (by decide), lit_one]
  exact ⟨⟨fun k => k.2, fun k => ⟨h, k⟩⟩, Iff.rfl, Iff.rfl⟩

/-- On every day since 1980, Article 25 states exactly one of 8, 6, or 4 years. -/
theorem presidential_term_exactly_one (h : 19800811 ≤ d) :
    (if a25.speaks d law!"ocho años" then 1 else 0) +
    (if a25.speaks d law!"seis años" then 1 else 0) +
    (if a25.speaks d law!"cuatro años" then 1 else 0) = 1 := by
  obtain ⟨h8, h6, h4⟩ := presidential_term_partition h
  by_cases d1 : d < 19940304
  · have e8 : a25.speaks d law!"ocho años" = true := h8.mpr d1
    have e6 : a25.speaks d law!"seis años" = false :=
      Bool.eq_false_iff.mpr (fun k => by have := (h6.mp k).1; omega)
    have e4 : a25.speaks d law!"cuatro años" = false :=
      Bool.eq_false_iff.mpr (fun k => by have := h4.mp k; omega)
    simp [e8, e6, e4]
  · by_cases d2 : d < 20050826
    · have e8 : a25.speaks d law!"ocho años" = false :=
        Bool.eq_false_iff.mpr (fun k => d1 (h8.mp k))
      have e6 : a25.speaks d law!"seis años" = true := h6.mpr ⟨by omega, d2⟩
      have e4 : a25.speaks d law!"cuatro años" = false :=
        Bool.eq_false_iff.mpr (fun k => by have := h4.mp k; omega)
      simp [e8, e6, e4]
    · have e8 : a25.speaks d law!"ocho años" = false :=
        Bool.eq_false_iff.mpr (fun k => d1 (h8.mp k))
      have e6 : a25.speaks d law!"seis años" = false :=
        Bool.eq_false_iff.mpr (fun k => d2 (h6.mp k).2)
      have e4 : a25.speaks d law!"cuatro años" = true := h4.mpr (by omega)
      simp [e8, e6, e4]

/-- 11. Article 49 (pre-2005 Art. 45) provided for life senators (`con carácter vitalicio`) from 1980 until Ley 20.050 (26 August 2005). -/
theorem life_senators (h : 19800811 ≤ d) :
    a49.speaks d law!"con carácter vitalicio" = lit [19800811, 20050826] d :=
  Article.follows_speaks (by decide +kernel) h

/-- 12. Article 101 (pre-2005 Art. 90) charged the Armed Forces and Carabineros with guaranteeing the institutional order
(`garantizar el orden institucional`) from 1980 until Ley 20.050 (26 August 2005). -/
theorem armed_forces_guarantors (h : 19800811 ≤ d) :
    a101.speaks d law!"garantizar el orden institucional" = lit [19800811, 20050826] d :=
  Article.follows_speaks (by decide +kernel) h

/-- 13. Article 127 (pre-2005 Art. 116) required two-thirds (`dos terceras partes`) for entrenched chapters
from Ley 18.825 (17 August 1989) until Ley 21.481 (23 August 2022). -/
theorem amendment_two_thirds (h : 19800811 ≤ d) :
    a127.speaks d law!"dos terceras partes" = lit [19890817, 20220823] d :=
  Article.follows_speaks (by decide +kernel) h

/-- 14. Article 127 set a uniform four-sevenths (`cuatro séptimas partes`) amendment quorum from 23 August 2022 onward. -/
theorem amendment_four_sevenths (h : 19800811 ≤ d) :
    a127.speaks d law!"cuatro séptimas partes" = lit [20220823] d :=
  Article.follows_speaks (by decide +kernel) h

/-- 15. Article 19 N° 12 mandated a film censorship system (`sistema de censura`) from 1980 until Ley 19.742 (25 August 2001). -/
theorem film_censorship (h : 19800811 ≤ d) :
    a19.speaks d law!"sistema de censura" = lit [19800811, 20010825] d :=
  Article.follows_speaks (by decide +kernel) h

/-- 16. Article 19 N° 4 constitutionalized personal data protection (`protección de sus datos personales`) on 16 June 2018 (Ley 21.096). -/
theorem data_protection (h : 19800811 ≤ d) :
    a19.speaks d law!"protección de sus datos personales" = lit [20180616] d :=
  Article.follows_speaks (by decide +kernel) h

/-- 17. Article 19 N° 1 constitutionalized neurorights (`desarrollo científico y tecnológico`) on 25 October 2021 (Ley 21.383). -/
theorem neurorights (h : 19800811 ≤ d) :
    a19.speaks d law!"desarrollo científico y tecnológico" = lit [20211025] d :=
  Article.follows_speaks (by decide +kernel) h

end Days
end Carta
