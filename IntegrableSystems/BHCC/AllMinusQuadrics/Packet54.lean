module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 54: initial direction supported at binary sites (21, 26). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet54Table : List TS :=
  [[[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], unpack 3 [4294967298], [], []],
   [[], [], [], []],
   [[], unpack 3 [4294967298], unpack 5 [340282367633991926110200389851668283395], unpack 5 [680564734554930389573574997283436494850]],
   [[], [], [], []],
   [[], [], [], []],
   [[], unpack 3 [4294967298], [], []],
   [[], unpack 3 [4294967298], unpack 5 [340282367713220088624464727445212233731], unpack 5 [680564734634158552087839334876980445186]],
   [[], [], [], []],
   [[], unpack 3 [4294967298], unpack 5 [340282367475535601081671714664580382723], unpack 5 [680564734396474064545046322096348594178]],
   [[], unpack 3 [4294967298], unpack 5 [340282367633991926110200389851668283395], unpack 5 [680564734554930389573574997283436494850]],
   [[], unpack 3 [8589934594], unpack 30 [9365245651674815419455780548030046579329509349169538417696065483061203267701685984156171162828585560710447899151607292996557896217889871314812931, 169230328364921697108414626232997020181220286457522167056334066186265867937418449265561383926923130279445955242248535919296514], unpack 113 [3121748551769669680142041339177931606240232879187100773321991546046490104172665843559796770372804552901716018131908608526180083397426863314829315, 15608742753033638605668430258192988804449047533002141190429389426256501527496972564185313730514638099955545703269316720761150138943822371382886402, 9365245652401654143751387438579370387217513883523179778383383543343156635239274537051288478501751448277042897188173766321952032472146596117610497, 6243497101358823187397262006195665708318367892322459750308369909165777508207469675796849660306258634096485118165758840026967182022811524632936450, 3121748555403863301789306119737844256039147468207854087396594516492699971642406683815340109208823028616220159620847774003649366044537257027698694, 3121748557584379474506896463572522069353443148475919970795137491714830001968789063874450776271339472021637939876045149418697208806274370734391304, 31217485503886761038280809516570094519116813227231444791091918564124836319758678897719708554208664202223072574495505866975576348756932620789481475, 2]]]

def packet54 (v : Vertex 5) : TS := packet54Table.getD (vertexCode v) []

theorem packet54_zero : ∀ v, pbeq ((packet54 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet54_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet54 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet54_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet54 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet54_output55 : pbeq
    ((seriesOf 3 (fun v ↦ packet54 (Fin.insertNth 4 true v)) family).getD 3 [])
    (generators.getD 55 []) = true := by
  decide +kernel

theorem jet55_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 55 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet54
    packet54_zero packet54_lower packet54_upper 4 true
  rwa [eq_of_pbeq packet54_output55] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
