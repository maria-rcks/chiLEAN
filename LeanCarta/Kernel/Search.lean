import LeanCarta.Kernel.Cite
/-!
# Searching every day since 1980 at once

`Text.contains` searches a text inside Lean's kernel so both `true` and `false`
answers are proved. Combined with `Article.on_const` and `Article.always_sound`,
a universal statement over every day `d ≥ 19800811` reduces to checking the
finitely many historical versions of that article.
-/

namespace Carta

namespace Text

def scan (t q : Text) : Nat → Bool
  | 0 => t.has 0 q
  | i + 1 => t.has (i + 1) q || scan t q i

/-- `q` occurs somewhere inside `t`. -/
def contains (t q : Text) : Bool := scan t q (t.len - q.len)

theorem scan_iff (t q : Text) : ∀ n, scan t q n = true ↔ ∃ i, i ≤ n ∧ t.has i q = true
  | 0 => by
    constructor
    · intro h; exact ⟨0, Nat.le_refl _, h⟩
    · rintro ⟨i, hi, h⟩
      have : i = 0 := by omega
      subst this; exact h
  | n + 1 => by
    simp only [scan, Bool.or_eq_true, scan_iff t q n]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, Nat.le_refl _, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases e : i = n + 1
      · subst e; exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩

theorem contains_iff {t q : Text} : t.contains q = true ↔ ∃ i, t.has i q = true := by
  unfold contains
  rw [scan_iff]
  constructor
  · rintro ⟨i, _, h⟩; exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    refine ⟨i, ?_, h⟩
    simp only [has, Bool.and_eq_true] at h
    have := Nat.le_of_ble_eq_true h.1
    omega

end Text

def hears : Option Text → Text → Bool
  | some t, q => t.contains q
  | none, _ => false

def Article.speaks (a : Article) (d : Day) (q : Text) : Bool :=
  hears (a.on d) q

theorem Article.speaks_iff {a : Article} {d : Day} {q : Text} :
    a.speaks d q = true ↔ Says a d q := by
  unfold speaks Says
  cases h : a.on d with
  | none => simp [hears]
  | some t =>
    simp only [hears, Text.contains_iff]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨t, i, rfl, hi⟩
    · rintro ⟨u, i, hu, hi⟩
      cases hu; exact ⟨i, hi⟩

/-- No edit falls strictly after `x` and on or before `y`. -/
def Article.quiet (a : Article) (x y : Day) : Bool :=
  a.edits.all (fun e => Nat.ble e.day x || Nat.blt y e.day)

/-- Between amendments, an article does not change. -/
theorem Article.on_const {a : Article} {x y d : Nat} (h : a.quiet x y = true)
    (h1 : x ≤ d) (h2 : d ≤ y) : a.on d = a.on x := by
  have : a.upTo d = a.upTo x := by
    unfold upTo
    apply List.filter_congr
    intro e he
    have := List.all_eq_true.mp h e he
    simp only [Bool.or_eq_true] at this
    rw [Bool.eq_iff_iff]
    rcases this with h' | h'
    · have := Nat.le_of_ble_eq_true h'
      exact ⟨fun _ => h', fun _ => Nat.ble_eq_true_of_le (by omega)⟩
    · have h3 : y < e.day := Nat.le_of_ble_eq_true h'
      constructor
      · intro h4; have := Nat.le_of_ble_eq_true h4; omega
      · intro h4; have := Nat.le_of_ble_eq_true h4; omega
  unfold on; rw [this]

/-- No edit occurs after `x`. -/
def Article.settled (a : Article) (x : Day) : Bool :=
  a.edits.all (fun e => Nat.ble e.day x)

theorem Article.on_settled {a : Article} {x d : Nat} (h : a.settled x = true)
    (h1 : x ≤ d) : a.on d = a.on x := by
  have : a.upTo d = a.upTo x := by
    unfold upTo
    apply List.filter_congr
    intro e he
    have h2 := Nat.le_of_ble_eq_true (List.all_eq_true.mp h e he)
    rw [Nat.ble_eq_true_of_le h2, Nat.ble_eq_true_of_le (Nat.le_trans h2 h1)]
  unfold on; rw [this]

theorem Article.speaks_const {a : Article} {x y d : Nat} {q : Text}
    (h : a.quiet x y = true) (h1 : x ≤ d) (h2 : d ≤ y) : a.speaks d q = a.speaks x q := by
  unfold speaks; rw [on_const h h1 h2]

theorem Article.speaks_settled {a : Article} {x d : Nat} {q : Text}
    (h : a.settled x = true) (h1 : x ≤ d) : a.speaks d q = a.speaks x q := by
  unfold speaks; rw [on_settled h h1]

theorem last_edit_before (d : Nat) : ∀ (es : List Edit) (s : Nat), s ≤ d →
    ∃ x, (x = s ∨ ∃ e ∈ es, x = e.day) ∧ s ≤ x ∧ x ≤ d ∧ ∀ e ∈ es, e.day ≤ d → e.day ≤ x
  | [], s, h => ⟨s, Or.inl rfl, Nat.le_refl _, h, by simp⟩
  | e :: es, s, h => by
    obtain ⟨x, hx, h1, h2, h3⟩ := last_edit_before d es s h
    by_cases c : e.day ≤ d ∧ x < e.day
    · refine ⟨e.day, Or.inr ⟨e, by simp, rfl⟩, Nat.le_trans h1 (Nat.le_of_lt c.2), c.1, ?_⟩
      intro f hf hd
      rcases List.mem_cons.mp hf with r | r
      · subst r; exact Nat.le_refl _
      · exact Nat.le_trans (h3 f r hd) (Nat.le_of_lt c.2)
    · refine ⟨x, ?_, h1, h2, ?_⟩
      · rcases hx with r | ⟨f, hf, r⟩
        · exact Or.inl r
        · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, r⟩
      · intro f hf hd
        rcases List.mem_cons.mp hf with r | r
        · subst r
          exact Nat.le_of_not_lt (fun k => c ⟨hd, k⟩)
        · exact h3 f r hd

/-- `P` holds on day `s` and on every subsequent edit date of `a`. -/
def Article.always (a : Article) (s : Day) (P : Option Text → Bool) : Bool :=
  P (a.on s) && a.edits.all (fun e => Nat.blt e.day s || P (a.on e.day))

/-- Therefore `P` holds on every single day `d ≥ s`. -/
theorem Article.always_sound {a : Article} {s d : Nat} {P : Option Text → Bool}
    (h : a.always s P = true) (hd : s ≤ d) : P (a.on d) = true := by
  unfold always at h
  rw [Bool.and_eq_true] at h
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
  rw [e]
  rcases hx with r | ⟨f, hf, r⟩
  · rw [r]; exact h.1
  · have := List.all_eq_true.mp h.2 f hf
    rw [Bool.or_eq_true] at this
    rcases this with k | k
    · have k' : f.day < s := Nat.le_of_ble_eq_true k
      exact absurd (r ▸ h1) (Nat.not_le_of_lt k')
    · rw [r]; exact k

/-- First byte offset of `q` in `t` at or after `i`. -/
def Text.findFrom (t q : Text) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, i => bif t.has i q then some i else findFrom t q k (i + 1)

/-- Substring of `t` starting at `p` and ending before the next `q`. -/
def Text.between (t p q : Text) : Text :=
  match t.findFrom p t.len 0 with
  | none => Text.empty
  | some i => match t.findFrom q (t.len - i) (i + p.len) with
    | none => t.slice i (t.len - i)
    | some j => t.slice i (j - i)

end Carta
