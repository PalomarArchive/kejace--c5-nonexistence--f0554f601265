module

public import IntegrableSystems.BHCC.SignCornersAllDeg.LinearFaces
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusHighDeg

/-!
# High-Degree (`d ≥ 5`) Sign-Corner Injectivity Bridge

Bridges `SignCornersAllDeg.defectSign` to `ConstBgAllDeg.torus_high_deg_injective`, proving
unconditionally over EVERY field `K` of characteristic zero and ALL 16 sign corners `s : Fin 4 → Bool`
that `defectSign s F = 0` implies `F = 0` for every homogeneous squarefree polynomial `F` of degree
`d ≥ 5`.

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.SignCornersAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.ConstBgAllDeg

/-- Sign-corner parameter vector `r_i = signVal (s i) ∈ {±1}` in `(Kˣ)⁴`. -/
def signParam {K : Type*} [CommRing K] (s : Fin 4 → Bool) : Fin 4 → K :=
  fun i ↦ signVal (s i)

theorem signParam_ne_zero {K : Type*} [Field K] [CharZero K] (s : Fin 4 → Bool) (i : Fin 4) :
    signParam (K := K) s i ≠ 0 := by
  unfold signParam signVal
  cases s i <;> norm_num

theorem segreGrad_signParam {K : Type*} [CommRing K] (s : Fin 4 → Bool) (v : Fin 16) :
    segreGrad (signParam (K := K) s) v = signGrad s (vtx v) := by
  unfold segreGrad signGrad signParam
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases vtx v i <;> simp

/-- **All-16-Sign-Corners High-Degree Injectivity (`d ≥ 5`):**
For every sign corner `s : Fin 4 → Bool` and every degree `d ≥ 5`, any homogeneous squarefree
polynomial `F` of degree `d` with `∀ z m, defectSign s F z m = 0` vanishes identically. -/
theorem defectSign_injective_of_ge_five {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool) {d : ℕ} (hd : 5 ≤ d)
    (F : MvPolynomial (Vertex 4) K) (hF : homogSqPart d F = F)
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s F z m = 0) :
    F = 0 := by
  refine torus_high_deg_injective (r := signParam (K := K) s) (signParam_ne_zero s) hd hF ?_
  intro e face
  let z : InitialData 4 K := fun v ↦ linSolTorus (signParam (K := K) s) e (vtx5Bit v.val)
  have hsol : (fun w : Vertex 5 ↦ linSolTorus (signParam (K := K) s) e (vtx5Bit w)) =
      linSolS s z := by
    refine linSolS_unique (fun _ ↦ rfl) (fun j ↦ ?_) ?_
    · have h := linSolTorus_lower_face (signParam (K := K) s) e j
      rw [← vtxEquiv.sum_comp (fun u : Vertex 4 ↦
        signGrad s u * linSolTorus (signParam (K := K) s) e (vtx5Bit (Fin.insertNth j false u)))]
      simpa only [vtxEquiv, Equiv.coe_fn_mk, segreGrad_signParam, insertBit] using h
    · have h := linSolTorus_upper0_face (signParam (K := K) s) e
      rw [← vtxEquiv.sum_comp (fun u : Vertex 4 ↦
        signGrad s u * linSolTorus (signParam (K := K) s) e (vtx5Bit (Fin.insertNth 0 true u)))]
      simpa only [vtxEquiv, Equiv.coe_fn_mk, segreGrad_signParam, insertBit] using h
  have hface_low (j : Fin 5) :
      faceEval (linSolTorus (signParam (K := K) s) e) j false = linLowerS s z j := by
    funext v
    have h1 := congrFun hsol (Fin.insertNth j false v)
    simpa only [faceEval, linLowerS, insertBit, vtx_vtxBit] using h1
  have hface_up (j : Fin 5) :
      faceEval (linSolTorus (signParam (K := K) s) e) j true = linUpperS s z j := by
    funext v
    have h1 := congrFun hsol (Fin.insertNth j true v)
    simpa only [faceEval, linUpperS, insertBit, vtx_vtxBit] using h1
  unfold consecDefect
  dsimp only
  rw [hface_up, hface_up, hface_low, hface_low]
  exact hdef z face

end IntegrableSystems.BHCC.SignCornersAllDeg
