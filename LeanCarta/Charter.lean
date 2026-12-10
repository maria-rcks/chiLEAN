import LeanCarta.Lang.Test
import LeanCarta.Const
/-!
# A test suite for the Chilean Constitution

Each `test` states a constitutional invariant that holds of the official BCN
LeyChile edition (`2026-04-16`), verified by Lean's kernel (`decide +kernel`).
Running `#test MiReforma` re-evaluates all 36 invariants against the amended
Constitution produced by a reform bill, showing which guarantees still hold and
which ones the bill would change.

A falling test is not always an error: some tests encode core guarantees whose
breakage should raise alarms, while others record concrete institutional rules
(voting age, term limits, amendment quorums) that a bill intentionally alters.
-/
namespace Carta

/-! ## Bases de la Institucionalidad -/

/-- People are born free and equal in dignity and rights (no longer "Los hombres"), and the family is the fundamental nucleus of society (Art. 1). -/
test personas_libres_e_iguales : a1.speaks now law!"Las personas nacen libres e iguales en dignidad y derechos" && a1.speaks now law!"La familia es el núcleo fundamental de la sociedad" && !a1.speaks now law!"Los hombres nacen libres"

/-- Chile is a unitary State with functionally and territorially decentralized administration (Art. 3). -/
test estado_unitario : a3.speaks now law!"El Estado de Chile es unitario" && a3.speaks now law!"funcional y territorialmente descentralizada"

/-- Chile is a democratic republic (Art. 4). -/
test republica_democratica : a4.speaks now law!"Chile es una república democrática"

/-- Sovereignty resides in the Nation and is limited by essential human rights under the Constitution and ratified treaties in force (Art. 5). -/
test soberania_y_derechos_humanos : a5.speaks now law!"La soberanía reside esencialmente en la Nación" && a5.speaks now law!"derechos esenciales que emanan de la naturaleza humana" && a5.speaks now law!"tratados internacionales ratificados por Chile y que se encuentren vigentes"

/-- State organs must submit to the Constitution, and any ultra vires act, even under extraordinary circumstances, is void (Arts. 6 and 7). -/
test supremacia_y_juridicidad : a6.speaks now law!"deben someter su acción a la Constitución" && a7.speaks now law!"ni aun a pretexto de circunstancias extraordinarias" && a7.speaks now law!"Todo acto en contravención a este artículo es nulo"

/-- Public office requires strict probity, and acts and resolutions of State organs are public unless a qualified-quorum law sets secrecy (Art. 8). -/
test probidad_y_publicidad : a8.speaks now law!"estricto cumplimiento al principio de probidad" && a8.speaks now law!"Son públicos los actos y resoluciones de los órganos del Estado"

/-- Terrorism in any form is by essence contrary to human rights (Art. 9). -/
test terrorismo_contrario_a_ddhh : a9.speaks now law!"El terrorismo, en cualquiera de sus formas, es por esencia contrario a los derechos humanos"

/-! ## Nacionalidad y Ciudadanía -/

/-- Persons born in Chilean territory are Chilean nationals by ius soli (Art. 10). -/
test nacionalidad_ius_soli : a10.speaks now law!"Los nacidos en el territorio de Chile"

/-- Chilean nationals acquire citizenship and voting rights at eighteen years of age (Art. 13). -/
test ciudadania_dieciocho_anos : a13.speaks now law!"hayan cumplido dieciocho años de edad"

/-- Voting is personal, equal, secret, and compulsory in elections and plebiscites, no longer voluntary (Art. 15). -/
test sufragio_obligatorio_y_secreto : a15.speaks now law!"el sufragio será personal, igualitario y secreto" && a15.speaks now law!"El sufragio será obligatorio en todas las elecciones y plebiscitos" && !a15.speaks now law!"voluntario"

/-! ## Derechos Fundamentales -/

/-- Right to life and physical and psychic integrity, with scientific and technological development safeguarding brain activity (Art. 19 N° 1). -/
test vida_integridad_y_neuroderechos : (((a19.on now).getD Text.empty).between law!"1º.- El derecho a la vida" law!"2º.- La igualdad ante" |>.contains law!"El derecho a la vida y a la integridad física y psíquica de la persona") && (((a19.on now).getD Text.empty).between law!"1º.- El derecho a la vida" law!"2º.- La igualdad ante" |>.contains law!"El desarrollo científico y tecnológico estará al servicio de las personas")

/-- Equality before the law: in Chile there is no privileged person or group, and men and women are equal before the law (Art. 19 N° 2). -/
test igualdad_ante_la_ley : (((a19.on now).getD Text.empty).between law!"2º.- La igualdad ante" law!"3º.- La igual protección" |>.contains law!"En Chile no hay persona ni grupo privilegiados") && (((a19.on now).getD Text.empty).between law!"2º.- La igualdad ante" law!"3º.- La igual protección" |>.contains law!"Hombres y mujeres son iguales ante la ley")

/-- Equal protection of the law and due process: every judgment must rest on a rational, fair, legally conducted prior proceeding (Art. 19 N° 3). -/
test debido_proceso : ((a19.on now).getD Text.empty).between law!"3º.- La igual protección" law!"4º.- El respeto y protección" |>.contains law!"procedimiento y una investigación racionales y justos"

/-- Private life, personal honor, and personal data are constitutionally protected (Art. 19 N° 4). -/
test privacidad_y_datos_personales : ((a19.on now).getD Text.empty).between law!"4º.- El respeto y protección" law!"5º.- La inviolabilidad" |>.contains law!"la protección de sus datos personales"

/-- Freedom of conscience and worship, and freedom to emit opinion and inform without prior censorship (Art. 19 N° 6 and N° 12). -/
test conciencia_y_expresion : (((a19.on now).getD Text.empty).between law!"6º.- La libertad de conciencia" law!"7º.- El derecho a la libertad" |>.contains law!"La libertad de conciencia") && (((a19.on now).getD Text.empty).between law!"12º.- La libertad de emitir" law!"13º.- El derecho a reunirse" |>.contains law!"sin censura previa")

/-- Every person has the right to live in an environment free from contamination (Art. 19 N° 8). -/
test medio_ambiente_libre : ((a19.on now).getD Text.empty).between law!"8º.- El derecho a vivir" law!"9º.- El derecho a la protección" |>.contains law!"medio ambiente libre de contaminación"

/-- Constitutional rights to health protection, education, and social security (Art. 19 N° 9, N° 10, and N° 18). -/
test salud_educacion_y_seguridad_social : (((a19.on now).getD Text.empty).between law!"9º.- El derecho a la protección" law!"10º.- El derecho a la educación" |>.contains law!"derecho a la protección de la salud") && (((a19.on now).getD Text.empty).between law!"10º.- El derecho a la educación" law!"11º.- La libertad de enseñanza" |>.contains law!"El derecho a la educación") && a19.speaks now law!"El derecho a la seguridad social"

/-- Right to assemble peacefully without prior permission or arms, and right to associate without prior permission (Art. 19 N° 13 and N° 15). -/
test reunion_y_asociacion : (((a19.on now).getD Text.empty).between law!"13º.- El derecho a reunirse" law!"14º.- El derecho de presentar" |>.contains law!"reunirse pacíficamente sin permiso previo y sin armas") && a19.speaks now law!"El derecho de asociarse sin permiso previo"

/-- Property in all its forms is protected; expropriation requires a law and full indemnity for patrimonial harm (Art. 19 N° 24). -/
test derecho_de_propiedad : a19.speaks now law!"El derecho de propiedad en sus diversas especies" && a19.speaks now law!"tendrá siempre derecho a indemnización por el daño patrimonial efectivamente causado"

/-- Anyone suffering arbitrary or illegal deprivation, disturbance, or threat to fundamental rights may petition the Court of Appeals (Art. 20). -/
test recurso_de_proteccion : a20.speaks now law!"Corte de Apelaciones respectiva" && a20.speaks now law!"restablecer el imperio del derecho y asegurar la debida protección del afectado"

/-- Personal liberty and individual security are backed by habeas corpus (recurso de amparo) for immediate judicial release (Art. 19 N° 7 and Art. 21). -/
test libertad_personal_y_amparo : (((a19.on now).getD Text.empty).between law!"7º.- El derecho a la libertad" law!"8º.- El derecho a vivir" |>.contains law!"derecho a la libertad personal y a la seguridad individual") && a21.speaks now law!"decretará su libertad inmediata"

/-! ## Gobierno y Estados de Excepción -/

/-- Government and administration of the State belong to the President of the Republic as Head of State (Art. 24). -/
test gobierno_presidencial : a24.speaks now law!"El gobierno y la administración del Estado corresponden al Presidente de la República, quien es el Jefe del Estado"

/-- The President serves a four-year term and may not be re-elected for the immediately following term (Art. 25). -/
test mandato_y_no_reeleccion : a25.speaks now law!"por el término de cuatro años" && a25.speaks now law!"no podrá ser reelegido para el período siguiente"

/-- Constitutional states of exception are strictly enumerated, and particular measures affecting rights remain open to judicial review (Arts. 39 and 45). -/
test estados_de_excepcion : a39.speaks now law!"guerra externa o interna, conmoción interior, emergencia y calamidad pública" && a45.speaks now law!"siempre existirá la garantía de recurrir ante las autoridades judiciales"

/-! ## Congreso Nacional -/

/-- The National Congress is bicameral, composed of the Chamber of Deputies and the Senate (Art. 46). -/
test congreso_bicameral : a46.speaks now law!"El Congreso Nacional se compone de dos ramas: la Cámara de Diputados y el Senado"

/-- Delegated legislative authority (decretos con fuerza de ley) may never exceed one year (Art. 64). -/
test delegacion_legislativa_un_ano : a64.speaks now law!"dictar disposiciones con fuerza de ley durante un plazo no superior a un año"

/-- Constitutional interpretive laws require four-sevenths, while organic constitutional and qualified-quorum laws require an absolute majority (Art. 66). -/
test quorum_leyes_especiales : a66.speaks now law!"interpreten preceptos constitucionales necesitarán, para su aprobación, modificación o derogación, de las cuatro séptimas partes" && a66.speaks now law!"ley orgánica constitucional y las leyes de quórum calificado se establecerán, modificarán o derogarán por la mayoría absoluta"

/-- If Congress does not dispatch the Budget Bill within sixty days of submission, the President's bill takes effect (Art. 67). -/
test presupuesto_sesenta_dias : a67.speaks now law!"si el Congreso no lo despachare dentro de los sesenta días contados desde su presentación, regirá el proyecto presentado por el Presidente de la República"

/-! ## Poder Judicial y Órganos Autónomos -/

/-- Adjudication belongs exclusively to courts established by law; neither the President nor Congress may exercise judicial functions (Art. 76). -/
test independencia_judicial : a76.speaks now law!"pertenece exclusivamente a los tribunales establecidos por la ley" && a76.speaks now law!"Ni el Presidente de la República ni el Congreso pueden, en caso alguno, ejercer funciones judiciales"

/-- An autonomous, hierarchical Ministerio Público exclusively directs criminal investigations and may never exercise judicial functions (Art. 83). -/
test ministerio_publico_autonomo : a83.speaks now law!"Un organismo autónomo, jerarquizado, con el nombre de Ministerio Público" && a83.speaks now law!"En caso alguno podrá ejercer funciones jurisdiccionales"

/-- The Constitutional Court consists of ten irremovable members serving nine-year non-renewable terms (Art. 92). -/
test tribunal_constitucional : a92.speaks now law!"Habrá un Tribunal Constitucional integrado por diez miembros" && a92.speaks now law!"Los miembros del Tribunal Constitucional serán inamovibles"

/-- An autonomous Contraloría General de la República controls the legality of administrative acts and audits public funds (Art. 98). -/
test contraloria_autonoma : a98.speaks now law!"Un organismo autónomo con el nombre de Contraloría General de la República ejercerá el control de la legalidad de los actos de la Administración"

/-- The Armed Forces and Carabineros, as armed bodies, are essentially obedient and non-deliberative (Art. 101). -/
test fuerzas_armadas_obedientes : a101.speaks now law!"son esencialmente obedientes y no deliberantes"

/-- The Central Bank is an autonomous technical body with its own patrimony (Art. 108). -/
test banco_central_autonomo : a108.speaks now law!"un organismo autónomo, con patrimonio propio, de carácter técnico, denominado Banco Central"

/-! ## Reforma Constitucional -/

/-- Constitutional amendments require four-sevenths of sitting deputies and senators in each Chamber, not two-thirds (Art. 127). -/
test quorum_reforma_cuatro_septimos : a127.speaks now law!"cuatro séptimas partes de los diputados y senadores en ejercicio" && !a127.speaks now law!"dos terceras partes"

/-- If the President rejects a reform and both Chambers insist by two-thirds, the President must promulgate it or call a plebiscite (Art. 128). -/
test veto_y_plebiscito_reforma : a128.speaks now law!"insistieren en su totalidad por las dos terceras partes" && a128.speaks now law!"a menos que consulte a la ciudadanía mediante plebiscito"

end Carta
