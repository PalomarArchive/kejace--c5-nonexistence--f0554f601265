module

public import IntegrableSystems.BHCC.Spec
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Affine conjugacy on the five-cube

An invertible affine change at each of the thirty-two vertices preserves the
original principal-open existence-and-uniqueness definition of consistency
when it takes every ordered face equation to a nonzero multiple of the same
new autonomous rule. The face identities are explicit hypotheses; arbitrary
vertex changes do not preserve autonomous consistency by themselves.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AffineCubeConjugacy

open Cube MvPolynomial

variable {K : Type*} [Field K]

/-- Substitute a separate affine map in each polynomial variable. -/
noncomputable def substitute {σ : Type*} (scale shift : σ → K) (P : MvPolynomial σ K) :
    MvPolynomial σ K :=
  bind₁ (fun v ↦ C (scale v) * X v + C (shift v)) P

/-- Evaluation commutes with separate affine substitutions in every variable. -/
theorem eval_substitute {σ : Type*} (scale shift f : σ → K) (P : MvPolynomial σ K) :
    eval f (substitute scale shift P) = eval (fun v ↦ scale v * f v + shift v) P := by
  change eval₂Hom (RingHom.id K) f _ = eval₂Hom (RingHom.id K) _ P
  rw [substitute, eval₂Hom_bind₁]
  congr 2
  funext v
  simp

/-- A coordinate-wise affine bijection transports original five-cube consistency
provided all ten ordered face equations become nonzero multiples of one rule. -/
theorem consistent5_of_face_affine {P Q : (Vertex 4 → K) → K}
    (scale shift : Vertex 5 → K) (unit : Fin 5 → Bool → K)
    (hscale : ∀ v, scale v ≠ 0) (hunit : ∀ i b, unit i b ≠ 0)
    (hface : ∀ (i : Fin 5) (b : Bool) (f : Vertex 4 → K),
      P (fun v ↦ scale (Fin.insertNth i b v) * f v + shift (Fin.insertNth i b v)) =
        unit i b * Q f)
    (hc : Consistent5 P) : Consistent5 Q := by
  obtain ⟨h, ⟨a₀, ha₀⟩, hcons⟩ := hc
  refine ⟨substitute (fun v : InitialVertex 4 ↦ scale v.val)
    (fun v ↦ shift v.val) h, ⟨fun v ↦ (a₀ v - shift v.val) / scale v.val, ?_⟩, ?_⟩
  · have e : (fun v : InitialVertex 4 ↦
        scale v.val * ((a₀ v - shift v.val) / scale v.val) + shift v.val) = a₀ :=
      funext fun v ↦
        (congrArg (fun z ↦ z + shift v.val)
          (mul_div_cancel₀ (a₀ v - shift v.val) (hscale v.val))).trans
            (sub_add_cancel (a₀ v) (shift v.val))
    simpa only [eval_substitute, e] using ha₀
  · intro p a ha
    rw [eval_substitute] at ha
    obtain ⟨F, ⟨hext, hF⟩, huniq⟩ := hcons p _ ha
    have hfaces (G : Vertex 5 → K) :
        SatisfiesFaces (equation P) p (fun v ↦ scale v * G v + shift v) ↔
          SatisfiesFaces (equation Q) p G := by
      simp only [SatisfiesFaces, equation, hface, mul_eq_zero, hunit, false_or]
    refine ⟨fun v ↦ (F v - shift v) / scale v, ⟨?_, ?_⟩, ?_⟩
    · exact fun v ↦ (div_eq_iff (hscale v.val)).2
        (by simpa [mul_comm] using congrArg (fun z ↦ z - shift v.val) (hext v))
    · apply (hfaces _).mp
      convert hF using 1
      exact funext fun v ↦
        (congrArg (fun z ↦ z + shift v)
          (mul_div_cancel₀ (F v - shift v) (hscale v))).trans
            (sub_add_cancel (F v) (shift v))
    · rintro G ⟨hGext, hG⟩
      have hFG : (fun v ↦ scale v * G v + shift v) = F :=
        huniq _ ⟨fun v ↦ congrArg (fun z ↦ scale v.val * z + shift v.val) (hGext v),
          (hfaces G).mpr hG⟩
      exact funext fun v ↦ (eq_div_iff (hscale v)).2
        (by simpa [mul_comm] using congrArg (fun z ↦ z - shift v) (congrFun hFG v))

end IntegrableSystems.BHCC.AffineCubeConjugacy
