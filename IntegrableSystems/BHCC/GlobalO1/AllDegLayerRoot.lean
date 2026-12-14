module

public import IntegrableSystems.BHCC.GlobalO1.AllDegLayer

/-! The endpoint discriminant at a constant layer root. -/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1
open Cube MvPolynomial
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
variable {K : Type*} [Field K] {P : MvPolynomial (Vertex 4) K}

theorem disc_id (a b g d c : K) (he : a*c*c+b*c+g*c+d=0) :
    a*d-b*g = -((a*c+b)*(a*c+g)) := by linear_combination a * he

theorem eval_allDegDisc_at_layer_root (hma : IsMultiAffine P) {c : K} (hroot : polyFn P (fun _ ↦ c) = 0) :
    eval (fun _ ↦ c) (allDegDisc P) =
    -(eval (fun _ ↦ c) (pderiv bot4V P) * eval (fun _ ↦ c) (pderiv top4V P)) :=
  let x : Fin 5 → K := fun _ ↦ c
  let e := eval (R := K) (fun _ : Fin 3 ↦ c)
  have hL : eval x (layerPoly P) = 0 := (eval_layerPoly P x).trans hroot
  have hd := disc_id (e (allDegAlpha P)) (e (allDegBeta P))
    (e (allDegGamma P)) (e (allDegDelta P)) c
    (by simpa only [layerPoly_eq_allDegDecomp hma, map_add, map_mul, eval_X,
                    eval_rename, Function.comp_def, x, e] using hL)
  have hb := (eval_allDegLayerGrad P bot4V x).symm.trans
    (congrArg (MvPolynomial.eval x) (allDegLayerGrad_bot4V hma))
  have ht := (eval_allDegLayerGrad P top4V x).symm.trans
    (congrArg (MvPolynomial.eval x) (allDegLayerGrad_top4V hma))
  have ha : eval (fun _ ↦ c) (allDegDisc P) =
      -((e (allDegAlpha P)*c + e (allDegBeta P)) *
        (e (allDegAlpha P)*c + e (allDegGamma P))) :=
    by simpa only [allDegDisc, map_sub, map_mul, e] using hd
  ha.trans (congrArg (fun z : K ↦ -z)
    (congrArg₂ (· * ·)
      (by simpa only [e, x, map_add, map_mul, eval_rename, Function.comp_def, eval_X]
            using hb.symm)
      (by simpa only [e, x, allDegA, map_add, map_mul, eval_rename, Function.comp_def, eval_X]
            using ht.symm)))

end IntegrableSystems.BHCC.GlobalO1
