module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbStep4A
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LevelInfMain

/-!
# Leaf `(β)`, `H₂`, Class `(A-const)`, Branch `(II'b)`, Subcase 2B-2 — Final Closure (`Close`)

Pure-kernel Lean formalization (arbitrary characteristic, `[Field K] [Infinite K]`,
zero `sorry` / `admit` / `native_decide`) of **Step 4 (`mA` & `mB` closed forms and
constancy proofs)** and **Final Assembly** (§7.1.1–7.1.2 & §7.2.1–7.2.2 of the accepted
paper proof `docs/conjectures/o1-leaf-beta-branch-iib-2b2.md`):

1. **Section 1 — Shared Step-4 Machinery:**
   - 3-variable support `S₃ = {b, u₂, u₃}`, shifts `shiftS3 : Fin 4 → NonTop4 → NonTop4`,
     and UFD coprime-ratio extraction `exists_coprime_ratio_S3`.
   - Universal 3-variable `(e02V, e12V, w0V)` cleared polynomial identities `clearedM1_xyz_eq_zero`
     and `clearedM2_xyz_eq_zero` (matching `clearedM1'_xyz_eq_zero` in `Step23`).
2. **Section 2 — Step 4, Case `mA` (`step4_case_mA_kill`):**
   - Exact closed form `(mA-form)` from `(M1)`, `(M1')`, `(M2)` ($r = 2$).
   - Proves `f(b, u₂, u₃) = d ∈ K` constant from `(mA-e01-4)` ($r = 3, 4$) and closes via
     `monomial_mA_const_kill`.
3. **Section 3 — Step 4, Case `mB` (`step4_case_mB_kill`):**
   - Exact closed form `(mB-form)` from `(M1)` and `(M2)` ($r = 2$).
   - Proves `g(b, u₂, u₃) = d ∈ K` constant from `(mB-e01-4)` ($r = 3, 4$) and closes via
     `monomial_mB_const_kill`.
4. **Section 4 — Final Assembly:**
   - `branchIIb_narrow_kill` and **`gapLeafBetaClassAconstBranchIIbNarrow_false`** discharging
     `O1OpenAssembly.GapLeafBetaClassAconstBranchIIbNarrow K` without importing `O1OpenAssembly`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section BranchIIbClose

variable {K : Type*} [Field K]

/-! ## 1. Shared Step-4 Machinery: `S₃`, `shiftS3`, UFD Reduced Ratio, Cleared `(M1)` & `(M2)` -/

/-- The 3-variable support `S₃ := {b, u₂, u₃}` surviving `L₀ = L₁ = L₂`. -/
def S3 : Finset NonTop4 := {bSubB, w1Sub 2, w1Sub 3}

/-- The four variable shifts mapping `S₃ = {b, u₂, u₃}` to:
- `0`: `{b, u₂, u₃}`
- `1`: `{u₀, w₀₂, w₀₃}`
- `2`: `{u₁, w₁₂, w₁₃}`
- `3`: `{w₀₁, y₃, y₂}` -/
def shiftS3 (k : Fin 4) (v : NonTop4) : NonTop4 :=
  match k with
  | 0 => v
  | 1 => if v = bSubB then w1Sub 0 else if v = w1Sub 2 then w02SubB else if v = w1Sub 3 then w03SubB else v
  | 2 => if v = bSubB then w1Sub 1 else if v = w1Sub 2 then w12SubB else if v = w1Sub 3 then w13SubB else v
  | 3 => if v = bSubB then w01SubB else if v = w1Sub 2 then w3Sub 3 else if v = w1Sub 3 then w3Sub 2 else v

private theorem rename_shiftS3_zero (Q : MvPolynomial NonTop4 K) :
    rename (shiftS3 0) Q = Q := by
  rw [show shiftS3 0 = id from funext fun _ ↦ rfl, rename_id]; rfl

private theorem coeff_zero_mul (p q : Polynomial K) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 :=
  Polynomial.mul_coeff_zero p q

private theorem coeff_one_mul (p q : Polynomial K) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [Finset.antidiagonal, add_comm]

private theorem field_clear_mA_e01 (t c0 c1 r0 r1 F2 Fr G2 Gr d20 d21 d22 d23 dr0 dr1 dr2 dr3 : K)
    (hd0 : 1 + r0 * t ≠ 0) (hd1 : 1 + r1 * t ≠ 0)
    (hcr : ((-c0 * t / (1 + r0 * t)) * (-c1 * t / (1 + r1 * t)) * (1 + d20 * t) * F2) *
        (t * (1 + dr1 * (-c1 * t / (1 + r1 * t))) * (1 + dr2 * (-c0 * t / (1 + r0 * t))) * Gr +
          dr3 * ((-c0 * t / (1 + r0 * t)) * (-c1 * t / (1 + r1 * t)) * (1 + dr0 * t) * Fr)) =
      ((-c0 * t / (1 + r0 * t)) * (-c1 * t / (1 + r1 * t)) * (1 + dr0 * t) * Fr) *
        (t * (1 + d21 * (-c1 * t / (1 + r1 * t))) * (1 + d22 * (-c0 * t / (1 + r0 * t))) * G2 +
          d23 * ((-c0 * t / (1 + r0 * t)) * (-c1 * t / (1 + r1 * t)) * (1 + d20 * t) * F2))) :
    (c0 * c1 * t ^ 3) *
      (((1 + d20 * t) * F2) *
          ((1 + r1 * t + dr1 * (-c1 * t)) * (1 + r0 * t + dr2 * (-c0 * t)) * Gr +
            c0 * c1 * dr3 * t * ((1 + dr0 * t) * Fr)) -
        ((1 + dr0 * t) * Fr) *
          ((1 + r1 * t + d21 * (-c1 * t)) * (1 + r0 * t + d22 * (-c0 * t)) * G2 +
            c0 * c1 * d23 * t * ((1 + d20 * t) * F2))) = 0 := by
  generalize (1 + r0 * t) = D0 at hd0 hcr ⊢
  generalize (1 + r1 * t) = D1 at hd1 hcr ⊢
  suffices h : (c0 * c1 * t ^ 3) *
      (((1 + d20 * t) * F2) *
          ((D1 + dr1 * (-c1 * t)) * (D0 + dr2 * (-c0 * t)) * Gr +
            c0 * c1 * dr3 * t * ((1 + dr0 * t) * Fr)) -
        ((1 + dr0 * t) * Fr) *
          ((D1 + d21 * (-c1 * t)) * (D0 + d22 * (-c0 * t)) * G2 +
            c0 * c1 * d23 * t * ((1 + d20 * t) * F2))) =
      D0 ^ 2 * D1 ^ 2 *
        (((-c0 * t / D0) * (-c1 * t / D1) * (1 + d20 * t) * F2) *
          (t * (1 + dr1 * (-c1 * t / D1)) * (1 + dr2 * (-c0 * t / D0)) * Gr +
            dr3 * ((-c0 * t / D0) * (-c1 * t / D1) * (1 + dr0 * t) * Fr)) -
        ((-c0 * t / D0) * (-c1 * t / D1) * (1 + dr0 * t) * Fr) *
          (t * (1 + d21 * (-c1 * t / D1)) * (1 + d22 * (-c0 * t / D0)) * G2 +
            d23 * ((-c0 * t / D0) * (-c1 * t / D1) * (1 + d20 * t) * F2))) by
    rw [h, hcr, sub_self, mul_zero]
  field_simp [hd0, hd1] <;> ring

private theorem field_clear_mB_e01 (t c0 c1 r0 r1 F2 Fr G2 Gr g20 g21 g22 g23 gr0 gr1 gr2 gr3 : K)
    (hd0 : 1 + r0 * t ≠ 0) (hd1 : 1 + r1 * t ≠ 0)
    (hcr : ((-c0 * t / (1 + r0 * t)) * t * (1 + g21 * (-c1 * t / (1 + r1 * t))) * F2) *
        ((-c1 * t / (1 + r1 * t)) * (1 + gr0 * t) * (1 + gr2 * (-c0 * t / (1 + r0 * t))) * Gr +
          gr3 * ((-c0 * t / (1 + r0 * t)) * t * (1 + gr1 * (-c1 * t / (1 + r1 * t))) * Fr)) =
      ((-c0 * t / (1 + r0 * t)) * t * (1 + gr1 * (-c1 * t / (1 + r1 * t))) * Fr) *
        ((-c1 * t / (1 + r1 * t)) * (1 + g20 * t) * (1 + g22 * (-c0 * t / (1 + r0 * t))) * G2 +
          g23 * ((-c0 * t / (1 + r0 * t)) * t * (1 + g21 * (-c1 * t / (1 + r1 * t))) * F2))) :
    (-c0 * t ^ 3) *
      (((1 + r1 * t + g21 * (-c1 * t)) * F2) *
          (-c1 * (1 + gr0 * t) * (1 + r0 * t + gr2 * (-c0 * t)) * Gr +
            -c0 * gr3 * t * ((1 + r1 * t + gr1 * (-c1 * t)) * Fr)) -
        ((1 + r1 * t + gr1 * (-c1 * t)) * Fr) *
          (-c1 * (1 + g20 * t) * (1 + r0 * t + g22 * (-c0 * t)) * G2 +
            -c0 * g23 * t * ((1 + r1 * t + g21 * (-c1 * t)) * F2))) = 0 := by
  generalize (1 + r0 * t) = D0 at hd0 hcr ⊢
  generalize (1 + r1 * t) = D1 at hd1 hcr ⊢
  suffices h : (-c0 * t ^ 3) *
      (((D1 + g21 * (-c1 * t)) * F2) *
          (-c1 * (1 + gr0 * t) * (D0 + gr2 * (-c0 * t)) * Gr +
            -c0 * gr3 * t * ((D1 + gr1 * (-c1 * t)) * Fr)) -
        ((D1 + gr1 * (-c1 * t)) * Fr) *
          (-c1 * (1 + g20 * t) * (D0 + g22 * (-c0 * t)) * G2 +
            -c0 * g23 * t * ((D1 + g21 * (-c1 * t)) * F2))) =
      D0 ^ 2 * D1 ^ 2 *
        (((-c0 * t / D0) * t * (1 + g21 * (-c1 * t / D1)) * F2) *
          ((-c1 * t / D1) * (1 + gr0 * t) * (1 + gr2 * (-c0 * t / D0)) * Gr +
            gr3 * ((-c0 * t / D0) * t * (1 + gr1 * (-c1 * t / D1)) * Fr)) -
        ((-c0 * t / D0) * t * (1 + gr1 * (-c1 * t / D1)) * Fr) *
          ((-c1 * t / D1) * (1 + g20 * t) * (1 + g22 * (-c0 * t / D0)) * G2 +
            g23 * ((-c0 * t / D0) * t * (1 + g21 * (-c1 * t / D1)) * F2))) by
    rw [h, hcr, sub_self, mul_zero]
  field_simp [hd0, hd1] <;> ring

private theorem field_clear_mA_q0 (x y d0 d1 c0n c1n F2 G2 FB2 A2 d20 d21 d22 d23 d0U3 r10 r11 r20 r21 r30 r31 : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hd0 : 1 + d0 * x ≠ 0) (hd1 : 1 + d1 * y ≠ 0) (hFB2 : FB2 ≠ 0)
    (h4 : G2 * (d20 - d0U3) + (y * c1n / (1 + d1 * y)) * G2 * (d21 - (r10 / y + r11)) +
      (x * c0n / (1 + d0 * x)) * G2 * (d22 - (r20 / x + r21)) -
      (x * c0n / (1 + d0 * x)) * (y * c1n / (1 + d1 * y)) * F2 *
        (d23 - (-(r30 / FB2) * A2 / (x * y) + r31)) = 0) :
    (1 + d0 * x) * (1 + d1 * y) * (G2 * (d20 - d0U3)) +
      (1 + d0 * x) * (c1n * G2) * (y * (d21 - r11) - r10) +
      (1 + d1 * y) * (c0n * G2) * (x * (d22 - r21) - r20) -
      c0n * c1n * F2 * (x * y * (d23 - r31) + r30 / FB2 * A2) = 0 := by
  suffices h : (1 + d0 * x) * (1 + d1 * y) * (G2 * (d20 - d0U3)) +
      (1 + d0 * x) * (c1n * G2) * (y * (d21 - r11) - r10) +
      (1 + d1 * y) * (c0n * G2) * (x * (d22 - r21) - r20) -
      c0n * c1n * F2 * (x * y * (d23 - r31) + r30 / FB2 * A2) =
      (1 + d0 * x) * (1 + d1 * y) *
        (G2 * (d20 - d0U3) + (y * c1n / (1 + d1 * y)) * G2 * (d21 - (r10 / y + r11)) +
          (x * c0n / (1 + d0 * x)) * G2 * (d22 - (r20 / x + r21)) -
          (x * c0n / (1 + d0 * x)) * (y * c1n / (1 + d1 * y)) * F2 *
            (d23 - (-(r30 / FB2) * A2 / (x * y) + r31))) by
    rw [h, h4, mul_zero]
  field_simp [hx, hy, hd0, hd1, hFB2]; ring

private theorem field_clear_mA_U2_U3 (x y d0 d1 c0n c1n F2 G2 A2 d20 d21 d22 d23 d0U3 P1 Q1 P2m Q2 P3m Q3 : K)
    (hd0 : 1 + d0 * x ≠ 0) (hd1 : 1 + d1 * y ≠ 0) (hA2 : A2 ≠ 0) (hQ1 : Q1 ≠ 0) (hQ2 : Q2 ≠ 0) (hQ3 : Q3 ≠ 0)
    (h4 : G2 * (d20 - d0U3) + (y * c1n / (1 + d1 * y)) * G2 * (d21 - P1 / Q1) +
      (x * c0n / (1 + d0 * x)) * G2 * (d22 - P2m / Q2) -
      (x * c0n / (1 + d0 * x)) * (y * c1n / (1 + d1 * y)) * F2 * (d23 - P3m / A2 / (Q3 / A2)) = 0) :
    (1 + d0 * x) * (1 + d1 * y) * Q1 * Q2 * Q3 * (G2 * (d20 - d0U3)) +
      y * (c1n * G2) * (1 + d0 * x) * Q2 * Q3 * (d21 * Q1 - P1) +
      x * (c0n * G2) * (1 + d1 * y) * Q1 * Q3 * (d22 * Q2 - P2m) -
      x * y * (c0n * c1n * F2) * Q1 * Q2 * (d23 * Q3 - P3m) = 0 := by
  suffices h : (1 + d0 * x) * (1 + d1 * y) * Q1 * Q2 * Q3 * (G2 * (d20 - d0U3)) +
      y * (c1n * G2) * (1 + d0 * x) * Q2 * Q3 * (d21 * Q1 - P1) +
      x * (c0n * G2) * (1 + d1 * y) * Q1 * Q3 * (d22 * Q2 - P2m) -
      x * y * (c0n * c1n * F2) * Q1 * Q2 * (d23 * Q3 - P3m) =
      (1 + d0 * x) * (1 + d1 * y) * Q1 * Q2 * Q3 *
        (G2 * (d20 - d0U3) + (y * c1n / (1 + d1 * y)) * G2 * (d21 - P1 / Q1) +
          (x * c0n / (1 + d0 * x)) * G2 * (d22 - P2m / Q2) -
          (x * c0n / (1 + d0 * x)) * (y * c1n / (1 + d1 * y)) * F2 * (d23 - P3m / A2 / (Q3 / A2))) by
    rw [h, h4, mul_zero]
  field_simp [hd0, hd1, hA2, hQ1, hQ2, hQ3] <;> ring

private theorem field_clear_mA_U2_U4 (x y d0 d1 c0n c1n F2 G2 d20 d21 d22 d23 d40 d41 d42 d43 : K)
    (hd0 : 1 + d0 * x ≠ 0) (hd1 : 1 + d1 * y ≠ 0)
    (h4 : G2 * (d20 - d40) + (y * c1n / (1 + d1 * y)) * G2 * (d21 - d41) +
      (x * c0n / (1 + d0 * x)) * G2 * (d22 - d42) -
      (x * c0n / (1 + d0 * x)) * (y * c1n / (1 + d1 * y)) * F2 * (d23 - d43) = 0) :
    (1 + d0 * x) * (1 + d1 * y) * (G2 * (d20 - d40)) +
      y * (1 + d0 * x) * (c1n * G2 * (d21 - d41)) +
      x * (1 + d1 * y) * (c0n * G2 * (d22 - d42)) -
      x * y * (c0n * c1n * F2 * (d23 - d43)) = 0 := by
  suffices h : (1 + d0 * x) * (1 + d1 * y) * (G2 * (d20 - d40)) +
      y * (1 + d0 * x) * (c1n * G2 * (d21 - d41)) +
      x * (1 + d1 * y) * (c0n * G2 * (d22 - d42)) -
      x * y * (c0n * c1n * F2 * (d23 - d43)) =
      (1 + d0 * x) * (1 + d1 * y) *
        (G2 * (d20 - d40) + (y * c1n / (1 + d1 * y)) * G2 * (d21 - d41) +
          (x * c0n / (1 + d0 * x)) * G2 * (d22 - d42) -
          (x * c0n / (1 + d0 * x)) * (y * c1n / (1 + d1 * y)) * F2 * (d23 - d43)) by
    rw [h, h4, mul_zero]
  field_simp [hd0, hd1] <;> ring

private theorem frac_lin_div (A B C Z : K) (hZ : Z ≠ 0) (hC : C ≠ 0) :
    (A + Z * B) / (Z * C) = (A / C) / Z + B / C := by
  rw [add_div, mul_div_mul_left _ _ hZ, div_div, mul_comm Z C]

private theorem frac_lin_div_rat (A B C X D : K) (hX : X ≠ 0) (hD : D ≠ 0) (hC : C ≠ 0) :
    (A + X / D * B) / (X / D * C) = (A / C) * D / X + B / C := by
  rw [frac_lin_div _ _ _ _ (div_ne_zero hX hD) hC, div_div_eq_mul_div]

private theorem S3_no_u3_targets {R : MvPolynomial NonTop4 K} (hRS : R.vars ⊆ S3) :
    w03SubB ∉ R.vars ∧ w13SubB ∉ R.vars ∧ w3Sub 2 ∉ R.vars := by
  have hmem (u : NonTop4) (hu : u ≠ bSubB ∧ u ≠ w1Sub 2 ∧ u ≠ w1Sub 3) : u ∉ R.vars := fun hm ↦ by
    have h1 := hRS hm; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h | h
    · exact hu.1 h
    · exact hu.2.1 h
    · exact hu.2.2 h
  exact ⟨hmem _ ⟨by decide, by decide, by decide⟩,
    hmem _ ⟨by decide, by decide, by decide⟩,
    hmem _ ⟨by decide, by decide, by decide⟩⟩

private theorem field_clear_mB_q0 (x y d0 d1 c0n c1n F2 G2 Z2n D2 g20 g21 g22 g23 g30 r10 r11 r20 r21 r30 r31 : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hZ2n : Z2n ≠ 0)
    (h4 : G2 * (c1n * (1 + d1 * y) / y) * (g20 - g30) +
      G2 * (c1n * (1 + d1 * y) / y) ^ 2 * (g21 - (r10 / y + r11)) -
      G2 * (c0n * (1 + d0 * x) / x) * (c1n * (1 + d1 * y) / y) * (g22 - (r20 / x + r21)) +
      F2 * (c0n * (1 + d0 * x) / x) * (g23 - (r30 * D2 / (x * Z2n) + r31)) = 0) :
    x ^ 2 * y ^ 2 * Z2n * (G2 * c1n * (g20 - g30) * (1 + d1 * y)) +
      x ^ 2 * Z2n * (G2 * c1n ^ 2 * (1 + d1 * y) ^ 2 * (y * (g21 - r11) - r10)) -
      y ^ 2 * Z2n * (G2 * c0n * c1n * (1 + d0 * x) * (1 + d1 * y) * (x * (g22 - r21) - r20)) +
      y ^ 3 * (F2 * c0n * (1 + d0 * x) * (x * Z2n * (g23 - r31) - D2 * r30)) = 0 := by
  field_simp [hx, hy, hZ2n] at h4; linear_combination h4

private theorem field_clear_mB_kill (x y d0 d1 c0n c1n F2 G2 D2 g20 g21 g22 g23 g30 P1 Q1 P2 Q2 P3 Q3 : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hQ1 : Q1 ≠ 0) (hQ2 : Q2 ≠ 0) (hQ3 : Q3 ≠ 0) (hD2 : D2 ≠ 0)
    (h4 : G2 * (c1n * (1 + d1 * y) / y) * (g20 - g30) +
      G2 * (c1n * (1 + d1 * y) / y) ^ 2 * (g21 - P1 / Q1) -
      G2 * (c0n * (1 + d0 * x) / x) * (c1n * (1 + d1 * y) / y) * (g22 - P2 / Q2) +
      F2 * (c0n * (1 + d0 * x) / x) * (g23 - P3 / D2 / (Q3 / D2)) = 0) :
    x * y * Q1 * Q2 * Q3 * (G2 * c1n * (g20 - g30) * (1 + d1 * y)) +
      x * Q2 * Q3 * (G2 * c1n ^ 2 * (1 + d1 * y) ^ 2 * (g21 * Q1 - P1)) -
      y * Q1 * Q3 * (G2 * c0n * c1n * (1 + d0 * x) * (1 + d1 * y) * (g22 * Q2 - P2)) +
      y ^ 2 * Q1 * Q2 * (F2 * c0n * (1 + d0 * x) * (g23 * Q3 - P3)) = 0 := by
  field_simp [hx, hy, hQ1, hQ2, hQ3, hD2] at h4; linear_combination h4

private theorem field_clear_mB_U2_U4 (x y d0 d1 c0n c1n F2 G2 g20 g21 g22 g23 g40 g41 g42 g43 : K)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h4 : G2 * (c1n * (1 + d1 * y) / y) * (g20 - g40) +
      G2 * (c1n * (1 + d1 * y) / y) ^ 2 * (g21 - g41) -
      G2 * (c0n * (1 + d0 * x) / x) * (c1n * (1 + d1 * y) / y) * (g22 - g42) +
      F2 * (c0n * (1 + d0 * x) / x) * (g23 - g43) = 0) :
    x * y * (G2 * c1n * (g20 - g40) * (1 + d1 * y)) +
      x * (G2 * c1n ^ 2 * (g21 - g41) * (1 + d1 * y) ^ 2) -
      y * (G2 * c0n * c1n * (g22 - g42) * (1 + d0 * x) * (1 + d1 * y)) +
      y ^ 2 * (F2 * c0n * (g23 - g43) * (1 + d0 * x)) = 0 := by
  field_simp [hx, hy] at h4; linear_combination h4

theorem shiftS3_injOn (k : Fin 4) : Set.InjOn (shiftS3 k) (S3 : Set NonTop4) := by
  intro u hu v hv heq
  simp only [Finset.mem_coe, S3, Finset.mem_insert, Finset.mem_singleton] at hu hv
  fin_cases k <;> rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | rfl | exact absurd heq (by decide)

theorem rename_shiftS3_ne_zero (k : Fin 4) {Q : MvPolynomial NonTop4 K}
    (hQS : Q.vars ⊆ S3) (hQne : Q ≠ 0) : rename (shiftS3 k) Q ≠ 0 := by
  intro h0
  -- Build a left-inverse map `g : NonTop4 → NonTop4` of `shiftS3 k` on `S3`:
  let g : NonTop4 → NonTop4 := fun w ↦
    if w = shiftS3 k bSubB then bSubB
    else if w = shiftS3 k (w1Sub 2) then w1Sub 2
    else if w = shiftS3 k (w1Sub 3) then w1Sub 3
    else w
  have hg_left : ∀ v ∈ S3, g (shiftS3 k v) = v := by
    intro v hv
    simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hv
    fin_cases k <;> rcases hv with rfl | rfl | rfl <;> decide
  have hback : rename g (rename (shiftS3 k) Q) = Q := by
    rw [rename_rename, rename_eq]
    conv_rhs => rw [← aeval_X_left_apply (R := K) Q]
    exact aeval_congr_vars fun v hv ↦ by simp [Function.comp, hg_left v (hQS hv)]
  rw [h0, map_zero] at hback
  exact hQne hback.symm

theorem deg_le_one_rename_shiftS3 (k : Fin 4) {Q : MvPolynomial NonTop4 K}
    (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQS : Q.vars ⊆ S3) :
    ∀ v, (rename (shiftS3 k) Q).degreeOf v ≤ 1 := by
  intro v
  rw [Q.as_sum, map_sum]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [monomial_eq, map_mul, rename_C, Finsupp.prod, map_prod]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  have hsub : m.support ⊆ S3 := fun u hu ↦ hQS ((mem_vars_iff_mem_support u).mpr ⟨m, hm, hu⟩)
  by_cases hex : ∃ u ∈ m.support, shiftS3 k u = v
  · obtain ⟨u, hu, huv⟩ := hex
    rw [← Finset.mul_prod_erase m.support _ hu]
    refine (degreeOf_mul_le v _ _).trans ?_
    have hrest : (∏ w ∈ m.support.erase u, rename (shiftS3 k) (X w ^ m w : MvPolynomial NonTop4 K)).degreeOf v = 0 := by
      refine degreeOf_eq_zero_of_notMem_vars fun hmem ↦ ?_
      obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
      rw [map_pow, rename_X] at hvw
      have hvw' : v = shiftS3 k w :=
        Finset.mem_singleton.mp (by rw [← vars_X (R := K)]; exact vars_pow _ _ hvw)
      obtain ⟨hwne, hwS⟩ := Finset.mem_erase.mp hw
      exact hwne (shiftS3_injOn k (hsub hwS) (hsub hu) (hvw'.symm.trans huv.symm))
    rw [hrest, add_zero, map_pow, rename_X, huv]
    refine (degreeOf_pow_le v (X v : MvPolynomial NonTop4 K) (m u)).trans ?_
    rw [degreeOf_X_self, mul_one]; exact (monomial_le_degreeOf u hm).trans (hQd u)
  · push Not at hex
    have hnot : v ∉ (∏ w ∈ m.support, rename (shiftS3 k) (X w ^ m w : MvPolynomial NonTop4 K)).vars := fun hmem ↦ by
      obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
      rw [map_pow, rename_X] at hvw
      have hvw' : v = shiftS3 k w :=
        Finset.mem_singleton.mp (by rw [← vars_X (R := K)]; exact vars_pow _ _ hvw)
      exact hex w hw hvw'.symm
    rw [degreeOf_eq_zero_of_notMem_vars hnot]; exact Nat.zero_le 1

/-- Helper: if `Q.vars ⊆ ∅`, then `Q = C (Q.coeff 0)`. -/
theorem eq_C_of_vars_empty {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ K}
    (hempty : Q.vars = ∅) : Q = C (Q.coeff 0) := by
  have htot0 : Q.totalDegree = 0 := by
    rw [MvPolynomial.totalDegree]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
    have hm0 : m = 0 := Finsupp.support_eq_empty.mp
      (Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        have : v ∈ Q.vars := (mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩
        rw [hempty] at this; exact Finset.notMem_empty v this)
    simp [hm0]
  exact totalDegree_eq_zero_iff_eq_C.mp htot0

/-- Helper: for coprime multiaffine `p, q : MvPolynomial NonTop4 K` (`q ≠ 0`), if
`pairWronskian p q v = 0`, then `v ∉ p.vars ∧ v ∉ q.vars`! -/
theorem notMem_vars_of_coprime_pairWronskian_zero [Infinite K] {p q : MvPolynomial NonTop4 K}
    (hpd : ∀ v, p.degreeOf v ≤ 1) (hqd : ∀ v, q.degreeOf v ≤ 1) (hqne : q ≠ 0)
    (hcop : ∀ d : MvPolynomial NonTop4 K, d ∣ p → d ∣ q → IsUnit d)
    {v : NonTop4} (hWv : pairWronskian p q v = 0) :
    v ∉ p.vars ∧ v ∉ q.vars := by
  have hrel : p * pderiv v q = q * pderiv v p := by
    unfold pairWronskian at hWv; linear_combination -hWv
  have hkill {Q₁ Q₂ : MvPolynomial NonTop4 K} (hQ₂d : Q₂.degreeOf v ≤ 1)
      (hQ₂ne : Q₂ ≠ 0) (hv2 : v ∈ Q₂.vars)
      (hrel' : Q₁ * pderiv v Q₂ = Q₂ * pderiv v Q₁)
      (hcop' : ∀ d, d ∣ Q₁ → d ∣ Q₂ → IsUnit d) : False := by
    have hpd2_ne : pderiv v Q₂ ≠ 0 := fun h0 ↦ by
      have hdec := eq_X_mul_pderiv_add_evalZeroVar hQ₂d
      rw [h0, mul_zero, zero_add] at hdec
      exact notMem_vars_evalZeroVar v Q₂ (hdec ▸ hv2)
    obtain ⟨f, hfirr, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors Q₂ hQ₂ne
    have hex_r : ∃ r ∈ f, v ∈ r.vars := by
      by_contra hnot; push Not at hnot
      have hprod_not : v ∉ f.prod.vars := by
        have hind : ∀ s : Multiset (MvPolynomial NonTop4 K), (∀ r ∈ s, v ∉ r.vars) → v ∉ s.prod.vars := by
          intro s
          induction s using Multiset.induction_on with
          | empty => intro _; simp
          | cons a s ih =>
            intro hs; rw [Multiset.prod_cons]
            exact notMem_vars_mul_of_notMem (hs a (Multiset.mem_cons_self a s))
              (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
        exact hind f hnot
      obtain ⟨u, hu⟩ := hassoc
      obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
      have hQ2_not : v ∉ Q₂.vars := by
        rw [← hu, hc]; exact notMem_vars_mul_of_notMem hprod_not (by simp [vars_C])
      exact hQ2_not hv2
    obtain ⟨r, hrf, hvr⟩ := hex_r
    have hr_irred : Irreducible r := (hfirr r hrf).irreducible
    have hr_prime : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hr_irred
    have hr_dvd_Q2 : r ∣ Q₂ := (Multiset.dvd_prod hrf).trans hassoc.dvd
    have hr_dvd_mul : r ∣ Q₁ * pderiv v Q₂ := by rw [hrel']; exact dvd_mul_of_dvd_left hr_dvd_Q2 _
    rcases hr_prime.dvd_or_dvd hr_dvd_mul with hr1 | hrpd
    · exact hr_irred.not_isUnit (hcop' r hr1 hr_dvd_Q2)
    · obtain ⟨R, hR⟩ := hrpd
      have hRne : R ≠ 0 := fun h0 ↦ hpd2_ne (by rw [hR, h0, mul_zero])
      have hdeg0 : (pderiv v Q₂).degreeOf v = 0 :=
        degreeOf_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hQ₂d)
      rw [hR, degreeOf_mul_eq hr_irred.ne_zero hRne (n := v)] at hdeg0
      exact (mem_vars_iff_degreeOf_ne_zero.mp hvr) (by omega)
  refine ⟨fun hvp ↦ ?_, fun hvq ↦ ?_⟩
  · by_cases hp0 : p = 0
    · rw [hp0] at hvp; simp at hvp
    · exact hkill (hpd v) hp0 hvp hrel.symm (fun d hd1 hd2 ↦ hcop d hd2 hd1)
  · exact hkill (hqd v) hqne hvq hrel hcop

/-- **UFD Coprime-Ratio Reduction onto `S₃`:**
For multiaffine `Q, R : MvPolynomial NonTop4 K` with `R ≠ 0`, `Q.vars ⊆ S12`, `R.vars ⊆ S12`,
if `Q(L₀) R(L₁) = R(L₀) Q(L₁)` and `Q(L₁) R(L₂) = R(L₁) Q(L₂)` (as polynomials on `InitialVertex 4`),
then there exist coprime multiaffine `p, q : MvPolynomial NonTop4 K` with `q ≠ 0`, `p.vars ⊆ S3`,
`q.vars ⊆ S3`, and `q * Q = p * R`! -/
theorem exists_coprime_ratio_S3 [Infinite K] {Q R : MvPolynomial NonTop4 K}
    (hQd : ∀ v, Q.degreeOf v ≤ 1) (hRd : ∀ v, R.degreeOf v ≤ 1) (hRne : R ≠ 0)
    (hQS : Q.vars ⊆ S12) (hRS : R.vars ⊆ S12)
    (h01 : rename (lowerInitSub 0) Q * rename (lowerInitSub 1) R =
      rename (lowerInitSub 0) R * rename (lowerInitSub 1) Q)
    (h12 : rename (lowerInitSub 1) Q * rename (lowerInitSub 2) R =
      rename (lowerInitSub 1) R * rename (lowerInitSub 2) Q) :
    ∃ p q : MvPolynomial NonTop4 K,
      (∀ v, p.degreeOf v ≤ 1) ∧ (∀ v, q.degreeOf v ≤ 1) ∧ q ≠ 0 ∧
      p.vars ⊆ S3 ∧ q.vars ⊆ S3 ∧ q * Q = p * R ∧
      (∀ d : MvPolynomial NonTop4 K, d ∣ p → d ∣ q → IsUnit d) := by
  -- Step 1: Derive `Q(L₀) R(L₂) = R(L₀) Q(L₂)` as well:
  have h02 : rename (lowerInitSub 0) Q * rename (lowerInitSub 2) R =
      rename (lowerInitSub 0) R * rename (lowerInitSub 2) Q := by
    have hmul : rename (lowerInitSub 1) R *
        (rename (lowerInitSub 0) Q * rename (lowerInitSub 2) R -
         rename (lowerInitSub 0) R * rename (lowerInitSub 2) Q) = 0 := by
      linear_combination rename (lowerInitSub 2) R * h01 + rename (lowerInitSub 0) R * h12
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (rename_lowerInitSub_ne_zero 1 hRne))
  -- Step 2: Helper — if `lowerInitSub m₁ v` has bit `m₂ = true`, then `Q(L_{m₁}) R(L_{m₂}) = R(L_{m₁}) Q(L_{m₂})`
  -- immediately forces `pairWronskian Q R v = 0`!
  have hkill_var (m₁ m₂ : Fin 5) (v : NonTop4)
      (hbit : (lowerInitSub m₁ v).1 m₂ = true)
      (heq : rename (lowerInitSub m₁) Q * rename (lowerInitSub m₂) R =
        rename (lowerInitSub m₁) R * rename (lowerInitSub m₂) Q) :
      pairWronskian Q R v = 0 := by
    let e := lowerInitSub m₁ v
    have hpd := congrArg (pderiv e) heq
    have hnot_m2 (T : MvPolynomial NonTop4 K) : e ∉ (rename (lowerInitSub m₂) T).vars := fun hm ↦ by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m₂) T hm)
      have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 m₂) hw
      dsimp only [e] at hb
      rw [hbit] at hb
      simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb
      exact Bool.false_ne_true hb
    have hpd_m1 (T : MvPolynomial NonTop4 K) :
        pderiv e (rename (lowerInitSub m₁) T) = rename (lowerInitSub m₁) (pderiv v T) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
      rw [map_sub, eval_rename]
      -- Use `pderiv_rename` on injective `lowerInitSub m₁`:
      have hcomp : pderiv (lowerInitSub m₁ v) (rename (lowerInitSub m₁) T) =
          rename (lowerInitSub m₁) (pderiv v T) := by
        induction T using MvPolynomial.induction_on with
        | C c => simp [pderiv_C]
        | add T₁ T₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X T₁ u ih =>
          rw [map_mul, rename_X, Derivation.leibniz, Derivation.leibniz]
          simp only [smul_eq_mul, map_add, map_mul, rename_X, ih]
          by_cases huv : u = v
          · subst huv; simp [pderiv_X_self]
          · have hne : lowerInitSub m₁ u ≠ lowerInitSub m₁ v := fun h ↦ huv (lowerInitSub_injective m₁ h)
            simp [pderiv_X_of_ne huv, pderiv_X_of_ne hne]
      rw [hcomp, eval_rename, sub_self]
    rw [Derivation.leibniz, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars (hnot_m2 R), pderiv_eq_zero_of_notMem_vars (hnot_m2 Q),
      hpd_m1 Q, hpd_m1 R] at hpd
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero] at hpd
    have hW0 : rename (lowerInitSub m₂) R * rename (lowerInitSub m₁) (pairWronskian Q R v) = 0 := by
      unfold pairWronskian; rw [map_sub, map_mul, map_mul]
      linear_combination rename (lowerInitSub m₁) R * hpd - rename (lowerInitSub m₁) (pderiv v R) * heq
    have hren0 : rename (lowerInitSub m₁) (pairWronskian Q R v) = 0 :=
      (mul_eq_zero.mp hW0).resolve_left (rename_lowerInitSub_ne_zero m₂ hRne)
    exact MvPolynomial.rename_injective (lowerInitSub m₁) (lowerInitSub_injective m₁) (by simpa using hren0)
  -- Kill all variables `v ∉ S3`:
  have hW_zero : ∀ v : NonTop4, v ∉ S3 → pairWronskian Q R v = 0 := by
    intro v hv
    by_cases hvS : v ∈ S12
    · have hv_eq : v.1 = fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3 := by
        ext i; fin_cases i <;> rfl
      have hbool : ∀ b0 b1 b2 b3 : Bool,
          let w : Vertex 4 := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
          w ≠ top4V → w ≠ (w3Sub 0).1 → w ≠ (w3Sub 1).1 → w ≠ w23SubB.1 →
          w ≠ bSubB.1 → w ≠ (w1Sub 2).1 → w ≠ (w1Sub 3).1 →
          w = (w1Sub 0).1 ∨ w = w01SubB.1 ∨ w = w02SubB.1 ∨ w = w03SubB.1 ∨
          w = (w3Sub 2).1 ∨ w = (w3Sub 3).1 ∨ w = (w1Sub 1).1 ∨ w = w12SubB.1 ∨ w = w13SubB.1 := by
        intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
      simp only [S12, Finset.mem_erase] at hvS
      simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      have hne1 : v.1 ≠ (w3Sub 0).1 := fun h ↦ hvS.2.2.1 (Subtype.ext h)
      have hne2 : v.1 ≠ (w3Sub 1).1 := fun h ↦ hvS.2.1 (Subtype.ext h)
      have hne3 : v.1 ≠ w23SubB.1 := fun h ↦ hvS.1 (Subtype.ext h)
      have hne4 : v.1 ≠ bSubB.1 := fun h ↦ hv.1 (Subtype.ext h)
      have hne5 : v.1 ≠ (w1Sub 2).1 := fun h ↦ hv.2.1 (Subtype.ext h)
      have hne6 : v.1 ≠ (w1Sub 3).1 := fun h ↦ hv.2.2 (Subtype.ext h)
      rcases hbool (v.1 0) (v.1 1) (v.1 2) (v.1 3) (hv_eq ▸ v.2) (hv_eq ▸ hne1) (hv_eq ▸ hne2)
          (hv_eq ▸ hne3) (hv_eq ▸ hne4) (hv_eq ▸ hne5) (hv_eq ▸ hne6) with
        h | h | h | h | h | h | h | h | h
      · have : v = w1Sub 0 := Subtype.ext (hv_eq.trans h); subst this
        exact hkill_var 1 0 (w1Sub 0) (by decide) (by linear_combination -h01)
      · have : v = w01SubB := Subtype.ext (hv_eq.trans h); subst this
        exact hkill_var 2 1 w01SubB (by decide) (by linear_combination -h12)
      · have : v = w02SubB := Subtype.ext (hv_eq.trans h); subst this
        exact hkill_var 1 0 w02SubB (by decide) (by linear_combination -h01)
      · have : v = w03SubB := Subtype.ext (hv_eq.trans h); subst this
        exact hkill_var 1 0 w03SubB (by decide) (by linear_combination -h01)
      · have : v = w3Sub 2 := Subtype.ext (hv_eq.trans h); subst this
        exact hkill_var 2 1 (w3Sub 2) (by decide) (by linear_combination -h12)
      · have : v = w3Sub 3 := Subtype.ext (hv_eq.trans h); subst this
        exact hkill_var 2 1 (w3Sub 3) (by decide) (by linear_combination -h12)
      · have : v = w1Sub 1 := Subtype.ext (hv_eq.trans h); subst this
        exact hkill_var 0 2 (w1Sub 1) (by decide) h02
      · have : v = w12SubB := Subtype.ext (hv_eq.trans h); subst this
        exact hkill_var 0 2 w12SubB (by decide) h02
      · have : v = w13SubB := Subtype.ext (hv_eq.trans h); subst this
        exact hkill_var 0 2 w13SubB (by decide) h02
    · exact pairWronskian_eq_zero_of_notMem (fun hm ↦ hvS (hQS hm)) (fun hm ↦ hvS (hRS hm))
  -- Step 3: Cancel common non-unit factors of `Q, R` by strong induction on `R.totalDegree`:
  have hreduce : ∀ n : ℕ, ∀ Q' R' : MvPolynomial NonTop4 K, R'.totalDegree ≤ n → R' ≠ 0 →
      (∀ v, Q'.degreeOf v ≤ 1) → (∀ v, R'.degreeOf v ≤ 1) →
      (∀ v, v ∉ S3 → pairWronskian Q' R' v = 0) →
      ∃ p q : MvPolynomial NonTop4 K,
        (∀ v, p.degreeOf v ≤ 1) ∧ (∀ v, q.degreeOf v ≤ 1) ∧ q ≠ 0 ∧
        q * Q' = p * R' ∧ (∀ d, d ∣ p → d ∣ q → IsUnit d) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Q' R' hdeg hR'ne hQ'd hR'd hW'
      by_cases hcop : ∀ d : MvPolynomial NonTop4 K, d ∣ Q' → d ∣ R' → IsUnit d
      · exact ⟨Q', R', hQ'd, hR'd, hR'ne, by ring, hcop⟩
      · push Not at hcop
        obtain ⟨d, hdQ, hdR, hd_nu⟩ := hcop
        obtain ⟨Q'', hQ''⟩ := hdQ
        obtain ⟨R'', hR''⟩ := hdR
        have hd_ne : d ≠ 0 := fun h0 ↦ hR'ne (by rw [hR'', h0, zero_mul])
        have hR''_ne : R'' ≠ 0 := fun h0 ↦ hR'ne (by rw [hR'', h0, mul_zero])
        have hQ''d : ∀ v, Q''.degreeOf v ≤ 1 := fun v ↦ by
          by_cases hQ''0 : Q'' = 0
          · simp [hQ''0]
          · have h1 := hQ'd v; rw [hQ'', degreeOf_mul_eq hd_ne hQ''0 (n := v)] at h1; omega
        have hR''d : ∀ v, R''.degreeOf v ≤ 1 := fun v ↦ by
          have h1 := hR'd v; rw [hR'', degreeOf_mul_eq hd_ne hR''_ne (n := v)] at h1; omega
        have hd_pos : 0 < d.totalDegree := by
          by_contra h0; push Not at h0
          have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          have hc0 : d.coeff 0 ≠ 0 := fun h ↦ hd_ne (by rw [hC, h, map_zero])
          exact hd_nu (by rw [hC]; exact (IsUnit.mk0 (d.coeff 0) hc0).map C)
        have hlt : R''.totalDegree < n := by
          have hsum_deg : R'.totalDegree = d.totalDegree + R''.totalDegree := by
            rw [hR'', MvPolynomial.totalDegree_mul_of_isDomain hd_ne hR''_ne]
          omega
        have hW'' : ∀ v, v ∉ S3 → pairWronskian Q'' R'' v = 0 := fun v hv ↦ by
          have h1 := hW' v hv
          unfold pairWronskian at h1 ⊢
          rw [hQ'', hR'', Derivation.leibniz, Derivation.leibniz] at h1
          simp only [smul_eq_mul] at h1
          have hfac : (d * d) * (pderiv v Q'' * R'' - Q'' * pderiv v R'') = 0 := by linear_combination h1
          exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hd_ne hd_ne)
        obtain ⟨p, q, hpd, hqd, hqne, hrel, hcop'⟩ := ih R''.totalDegree hlt Q'' R'' le_rfl hR''_ne hQ''d hR''d hW''
        refine ⟨p, q, hpd, hqd, hqne, ?_, hcop'⟩
        rw [hQ'', hR'']; linear_combination d * hrel
  obtain ⟨p, q, hpd, hqd, hqne, hrel, hcop⟩ := hreduce R.totalDegree Q R le_rfl hRne hQd hRd hW_zero
  -- Step 4: Since `q * Q = p * R`, `pairWronskian p q v = 0` for all `v ∉ S3`, hence `p.vars, q.vars ⊆ S3`!
  have hWpq : ∀ v, v ∉ S3 → pairWronskian p q v = 0 := fun v hv ↦ by
    have hpd_rel := congrArg (pderiv v) hrel
    rw [Derivation.leibniz, Derivation.leibniz] at hpd_rel
    simp only [smul_eq_mul] at hpd_rel
    have hQR := hW_zero v hv
    unfold pairWronskian at hQR ⊢
    have hfac : (R * R) * (pderiv v p * q - p * pderiv v q) = 0 := by
      linear_combination q * q * hQR - R * q * hpd_rel + (q * pderiv v R + R * pderiv v q) * hrel
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hRne hRne)
  have hpS : p.vars ⊆ S3 := fun v hv ↦ by
    by_contra hnot
    exact (notMem_vars_of_coprime_pairWronskian_zero hpd hqd hqne hcop (hWpq v hnot)).1 hv
  have hqS : q.vars ⊆ S3 := fun v hv ↦ by
    by_contra hnot
    exact (notMem_vars_of_coprime_pairWronskian_zero hpd hqd hqne hcop (hWpq v hnot)).2 hv
  exact ⟨p, q, hpd, hqd, hqne, hpS, hqS, hrel, hcop⟩

/-- **Universal 3-variable `(e02V, e12V, w0V)` cleared `(M1)` identity:**
valid for ALL `(x, y, z) ∈ K³` at any generic `a : InitialData 4 K`! -/
theorem clearedM1_xyz_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (a : InitialData 4 K)
    (haA0_0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P) ≠ 0)
    (haA0_1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0)
    (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
    ∀ x y z : K,
      let A0_L0 := z * eval (a ∘ lowerInitSub 0) (A010 P) + x * eval (a ∘ lowerInitSub 0) (A001 P) +
          z * x * eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P)
      let B1_L0 := z * eval (a ∘ lowerInitSub 0) (B110 P) + x * eval (a ∘ lowerInitSub 0) (B101 P) +
          z * x * eval (a ∘ lowerInitSub 0) (AllZeroHyp.B111 P)
      let A0_L1 := z * eval (a ∘ lowerInitSub 1) (A010 P) + y * eval (a ∘ lowerInitSub 1) (A001 P) +
          z * y * eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P)
      let B1_L1 := z * eval (a ∘ lowerInitSub 1) (B110 P) + y * eval (a ∘ lowerInitSub 1) (B101 P) +
          z * y * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)
      let A0_L2 := z * eval (a ∘ lowerInitSub 2) (A010 P) + y * eval (a ∘ lowerInitSub 2) (A001 P) +
          z * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P)
      let B1_L2 := z * eval (a ∘ lowerInitSub 2) (B110 P) + y * eval (a ∘ lowerInitSub 2) (B101 P) +
          z * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P)
      let A1_L2 := z * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) + y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) +
          z * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P)
      let D2 := A0_L2 + x * A1_L2
      let N2 := -x * B1_L2
      let A0_U0_cl := D2 * y * eval (upperProf P a 0) (A010 P) +
          N2 * (eval (upperProf P a 0) (A001 P) + y * eval (upperProf P a 0) (AllZeroHyp.A011 P))
      let B1_U0_cl := D2 * y * eval (upperProf P a 0) (B110 P) +
          N2 * (eval (upperProf P a 0) (B101 P) + y * eval (upperProf P a 0) (AllZeroHyp.B111 P))
      let A0_U1_cl := D2 * x * eval (upperProf P a 1) (A010 P) +
          N2 * (eval (upperProf P a 1) (A001 P) + x * eval (upperProf P a 1) (AllZeroHyp.A011 P))
      let B1_U1_cl := D2 * x * eval (upperProf P a 1) (B110 P) +
          N2 * (eval (upperProf P a 1) (B101 P) + x * eval (upperProf P a 1) (AllZeroHyp.B111 P))
      B1_L0 * A0_L1 * A0_U0_cl * B1_U1_cl = B1_L1 * A0_L0 * B1_U0_cl * A0_U1_cl := by
  have hMA := hb.cand.multiAffine
  let upd3 : (Fin 3 → K) → InitialData 4 K := fun v ↦
    update (update (update a e02V (v 0)) e12V (v 1)) w0V (v 2)
  let emb3 : MvPolynomial (InitialVertex 4) K →+* MvPolynomial (Fin 3) K :=
    MvPolynomial.eval₂Hom C (fun w ↦
      if w = w0V then X 2 else if w = e12V then X 1 else if w = e02V then X 0 else C (a w))
  have heval_emb3 (q : MvPolynomial (InitialVertex 4) K) (v : Fin 3 → K) :
      eval v (emb3 q) = eval (upd3 v) q := by
    change eval v (eval₂ C _ q) = _
    rw [eval_eval₂]; change eval₂ _ _ _ = eval₂ (RingHom.id K) _ _
    refine eval₂_congr_vars (by ext; simp) fun w _ ↦ ?_
    dsimp only [upd3]
    by_cases hw0 : w = w0V
    · subst hw0; simp
    · by_cases he12 : w = e12V
      · subst he12; simp [hw0]
      · by_cases he02 : w = e02V
        · subst he02; simp [hw0, he12]
        · simp [hw0, he12, he02]
  let A0_L0p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 0) (A010 P)) +
      X 0 * C (eval (a ∘ lowerInitSub 0) (A001 P)) + X 2 * X 0 * C (eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P))
  let B1_L0p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 0) (B110 P)) +
      X 0 * C (eval (a ∘ lowerInitSub 0) (B101 P)) + X 2 * X 0 * C (eval (a ∘ lowerInitSub 0) (AllZeroHyp.B111 P))
  let A0_L1p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 1) (A010 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 1) (A001 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P))
  let B1_L1p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 1) (B110 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 1) (B101 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P))
  let A0_L2p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 2) (A010 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 2) (A001 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P))
  let B1_L2p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 2) (B110 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 2) (B101 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P))
  let A1_L2p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P))
  let D2p : MvPolynomial (Fin 3) K := A0_L2p + X 0 * A1_L2p
  let N2p : MvPolynomial (Fin 3) K := -X 0 * B1_L2p
  let A0_U0p : MvPolynomial (Fin 3) K := D2p * X 1 * C (eval (upperProf P a 0) (A010 P)) +
      N2p * (C (eval (upperProf P a 0) (A001 P)) + X 1 * C (eval (upperProf P a 0) (AllZeroHyp.A011 P)))
  let B1_U0p : MvPolynomial (Fin 3) K := D2p * X 1 * C (eval (upperProf P a 0) (B110 P)) +
      N2p * (C (eval (upperProf P a 0) (B101 P)) + X 1 * C (eval (upperProf P a 0) (AllZeroHyp.B111 P)))
  let A0_U1p : MvPolynomial (Fin 3) K := D2p * X 0 * C (eval (upperProf P a 1) (A010 P)) +
      N2p * (C (eval (upperProf P a 1) (A001 P)) + X 0 * C (eval (upperProf P a 1) (AllZeroHyp.A011 P)))
  let B1_U1p : MvPolynomial (Fin 3) K := D2p * X 0 * C (eval (upperProf P a 1) (B110 P)) +
      N2p * (C (eval (upperProf P a 1) (B101 P)) + X 0 * C (eval (upperProf P a 1) (AllZeroHyp.B111 P)))
  let Phi : MvPolynomial (Fin 3) K := B1_L0p * A0_L1p * A0_U0p * B1_U1p - B1_L1p * A0_L0p * B1_U0p * A0_U1p
  let G3 : MvPolynomial (Fin 3) K :=
    emb3 (rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
      lowerA4 (polyFn P) 2 * lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4)
  have hG3_ne : G3 ≠ 0 := by
    intro h0
    let v0 : Fin 3 → K := fun i ↦ match i with | 0 => a e02V | 1 => a e12V | 2 => a w0V
    have hupd0 : upd3 v0 = a := by
      ext w; dsimp only [upd3, v0]
      by_cases hw0 : w = w0V
      · subst hw0; simp
      · by_cases he12 : w = e12V
        · subst he12; simp [hw0]
        · by_cases he02 : w = e02V
          · subst he02; simp [hw0, he12]
          · simp [hw0, he12, he02]
    have hev := congrArg (MvPolynomial.eval v0) h0
    rw [map_zero, heval_emb3, hupd0] at hev
    simp only [map_mul, eval_rename] at hev
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero haA0_0 haA0_1) (haA 2)) (haA 3)) (haA 4) hev
  -- Exact evaluation of `upd3 v` on `L₀, L₁, L₂, U₀, U₁` (independent of `(e02V, e12V, w0V)` on `S₁₂`!):
  have hL_S12 (m : Fin 5) (hm : m = 0 ∨ m = 1 ∨ m = 2) (v : Fin 3 → K)
      {Q : MvPolynomial NonTop4 K} (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w23SubB ∉ Q.vars) :
      eval (upd3 v ∘ lowerInitSub m) Q = eval (a ∘ lowerInitSub m) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    dsimp only [Function.comp, upd3]
    have hne : u ≠ w3Sub 0 ∧ u ≠ w3Sub 1 ∧ u ≠ w23SubB :=
      ⟨fun h ↦ hQ.1 (h ▸ hu), fun h ↦ hQ.2.1 (h ▸ hu), fun h ↦ hQ.2.2 (h ▸ hu)⟩
    have hw0_ne : lowerInitSub m u ≠ w0V := fun h ↦ hne.2.2 (lowerInitSub_injective m (h.trans (by rcases hm with rfl | rfl | rfl <;> decide)))
    have he12_ne : lowerInitSub m u ≠ e12V := fun h ↦ by
      rcases hm with rfl | rfl | rfl
      · have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 0) h
        simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb
        have he : e12V.1 0 = true := by decide
        rw [he] at hb; cases hb
      · exact hne.2.1 (lowerInitSub_injective 1 (h.trans (by decide)))
      · exact hne.2.1 (lowerInitSub_injective 2 (h.trans (by decide)))
    have he02_ne : lowerInitSub m u ≠ e02V := fun h ↦ by
      rcases hm with rfl | rfl | rfl
      · exact hne.2.1 (lowerInitSub_injective 0 (h.trans (by decide)))
      · have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) h
        simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb
        have he : e02V.1 1 = true := by decide
        rw [he] at hb; cases hb
      · exact hne.1 (lowerInitSub_injective 2 (h.trans (by decide)))
    simp [update_of_ne hw0_ne, update_of_ne he12_ne, update_of_ne he02_ne]
  have hU_S12 (r : Fin 5) (hr : r = 0 ∨ r = 1) (v : Fin 3 → K)
      {Q : MvPolynomial NonTop4 K} (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w23SubB ∉ Q.vars) :
      eval (upperProf P (upd3 v) r) Q = eval (upperProf P a r) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    have hne : u ≠ w3Sub 0 ∧ u ≠ w3Sub 1 ∧ u ≠ w23SubB :=
      ⟨fun h ↦ hQ.1 (h ▸ hu), fun h ↦ hQ.2.1 (h ▸ hu), fun h ↦ hQ.2.2 (h ▸ hu)⟩
    have hstep (e : InitialVertex 4) (he : e = e02V ∨ e = e12V ∨ e = w0V) (b : InitialData 4 K) (t : K) :
        upperProf P (update b e t) r u = upperProf P b r u := by
      refine upperProf_update_of_avoid hMA (fun hw h' ↦ ?_) (fun hw ↦ ?_) b t
      · rcases hr with rfl | rfl <;> rcases he with rfl | rfl | rfl
        · have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 0) h'
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb; exact absurd hb (by decide)
        · have hval : Fin.insertNth (α := fun _ ↦ Bool) 0 true u.1 = Fin.insertNth 0 true w23SubB.1 :=
            (congrArg Subtype.val h').trans (by decide)
          exact hne.2.2 (Subtype.ext (insertNth_bool_injective 0 true hval))
        · have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 0) h'
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb; exact absurd hb (by decide)
        · have hval : Fin.insertNth (α := fun _ ↦ Bool) 1 true u.1 = Fin.insertNth 1 true w23SubB.1 :=
            (congrArg Subtype.val h').trans (by decide)
          exact hne.2.2 (Subtype.ext (insertNth_bool_injective 1 true hval))
        · have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) h'
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb; exact absurd hb (by decide)
        · have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) h'
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb; exact absurd hb (by decide)
      · obtain ⟨heq_up, hmr⟩ := eq_upSlot_of_not_lt r u hw
        have hmiss : missCoord (Fin.insertNth r true u.1) = 3 ∨ missCoord (Fin.insertNth r true u.1) = 4 := by
          have hm_ne : missCoord (Fin.insertNth r true u.1) ≠ 0 ∧ missCoord (Fin.insertNth r true u.1) ≠ 1 ∧
              missCoord (Fin.insertNth r true u.1) ≠ 2 := by
            rcases hr with rfl | rfl
            · refine ⟨hmr, fun hm1 ↦ hne.1 (heq_up.trans (by rw [hm1]; decide)),
                fun hm2 ↦ hne.2.1 (heq_up.trans (by rw [hm2]; decide))⟩
            · refine ⟨fun hm0 ↦ hne.1 (heq_up.trans (by rw [hm0]; decide)), hmr,
                fun hm2 ↦ hne.2.1 (heq_up.trans (by rw [hm2]; decide))⟩
          generalize missCoord (Fin.insertNth r true u.1) = k at hm_ne ⊢
          rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) k with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hm_ne.1
          · exact absurd rfl hm_ne.2.1
          · exact absurd rfl hm_ne.2.2
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hmiss with hm | hm <;> rw [hm] <;> rcases he with rfl | rfl | rfl <;> decide
    dsimp only [upd3]
    rw [hstep w0V (Or.inr (Or.inr rfl)), hstep e12V (Or.inr (Or.inl rfl)), hstep e02V (Or.inl rfl)]
  have hPhi_zero : Phi = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG3_ne fun v hv ↦ ?_
    rw [heval_emb3] at hv
    simp only [map_mul, eval_rename] at hv
    have hvA0_0 : eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.A0 P) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))
    have hvA0_1 : eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))
    have hvA2 : eval (upd3 v) (lowerA4 (polyFn P) 2) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))
    have hvA3 : eval (upd3 v) (lowerA4 (polyFn P) 3) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hv)
    have hvA4 : eval (upd3 v) (lowerA4 (polyFn P) 4) ≠ 0 := right_ne_zero_of_mul hv
    have hvA234 : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval (upd3 v) (lowerA4 (polyFn P) m) ≠ 0 := fun m h0 h1 ↦ by
      rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl h1
      · exact hvA2
      · exact hvA3
      · exact hvA4
    have hM1 := branchIIb_U01_t0_rel hb.cand hb.hB0 (upd3 v) hvA0_0 hvA0_1 hvA234
    -- Evaluate all quantities at `upd3 v`:
    have he02 : upd3 v e02V = v 0 := by dsimp only [upd3]; simp [update_of_ne (by decide : e02V ≠ w0V), update_of_ne (by decide : e02V ≠ e12V)]
    have he12 : upd3 v e12V = v 1 := by dsimp only [upd3]; simp [update_of_ne (by decide : e12V ≠ w0V)]
    have hw0 : upd3 v w0V = v 2 := by dsimp only [upd3]; simp
    have hA0_L0_eq : eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.A0 P) = eval v A0_L0p := by
      rw [hb.A0_decomp]; simp only [map_add, map_mul, eval_X, Function.comp,
        show lowerInitSub 0 w23SubB = w0V from by decide, show lowerInitSub 0 (w3Sub 1) = e02V from by decide,
        hw0, he02, hL_S12 0 (Or.inl rfl) v hb.A010_dead, hL_S12 0 (Or.inl rfl) v hb.A001_dead,
        hL_S12 0 (Or.inl rfl) v hb.A011_dead, A0_L0p, eval_C]
    have hB1_L0_eq : eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.B1 P) = eval v B1_L0p := by
      rw [hb.B1_decomp]; simp only [map_add, map_mul, eval_X, Function.comp,
        show lowerInitSub 0 w23SubB = w0V from by decide, show lowerInitSub 0 (w3Sub 1) = e02V from by decide,
        hw0, he02, hL_S12 0 (Or.inl rfl) v hb.B110_dead, hL_S12 0 (Or.inl rfl) v hb.B101_dead,
        hL_S12 0 (Or.inl rfl) v hb.B111_dead, B1_L0p, eval_C]
    have hA0_L1_eq : eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) = eval v A0_L1p := by
      rw [hb.A0_decomp]; simp only [map_add, map_mul, eval_X, Function.comp,
        show lowerInitSub 1 w23SubB = w0V from by decide, show lowerInitSub 1 (w3Sub 1) = e12V from by decide,
        hw0, he12, hL_S12 1 (Or.inr (Or.inl rfl)) v hb.A010_dead, hL_S12 1 (Or.inr (Or.inl rfl)) v hb.A001_dead,
        hL_S12 1 (Or.inr (Or.inl rfl)) v hb.A011_dead, A0_L1p, eval_C]
    have hB1_L1_eq : eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) = eval v B1_L1p := by
      rw [hb.B1_decomp]; simp only [map_add, map_mul, eval_X, Function.comp,
        show lowerInitSub 1 w23SubB = w0V from by decide, show lowerInitSub 1 (w3Sub 1) = e12V from by decide,
        hw0, he12, hL_S12 1 (Or.inr (Or.inl rfl)) v hb.B110_dead, hL_S12 1 (Or.inr (Or.inl rfl)) v hb.B101_dead,
        hL_S12 1 (Or.inr (Or.inl rfl)) v hb.B111_dead, B1_L1p, eval_C]
    have hA110_dead : w3Sub 0 ∉ (AllZeroHyp.A110 P).vars ∧ w3Sub 1 ∉ (AllZeroHyp.A110 P).vars ∧ w23SubB ∉ (AllZeroHyp.A110 P).vars :=
      ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))),
       notMem_vars_evalZeroVar _ _, notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A1_deg w23SubB))⟩
    have hA101_dead : w3Sub 0 ∉ (AllZeroHyp.A101 P).vars ∧ w3Sub 1 ∉ (AllZeroHyp.A101 P).vars ∧ w23SubB ∉ (AllZeroHyp.A101 P).vars :=
      ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))),
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A1_deg (w3Sub 1))), notMem_vars_evalZeroVar _ _⟩
    have hA111_dead : w3Sub 0 ∉ (AllZeroHyp.A111 P).vars ∧ w3Sub 1 ∉ (AllZeroHyp.A111 P).vars ∧ w23SubB ∉ (AllZeroHyp.A111 P).vars :=
      ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))),
       notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A1_deg (w3Sub 1))),
       notMem_vars_pderiv_of_degreeOf_le_one (deg_le_one_pd hb.A1_deg (w3Sub 1) w23SubB)⟩
    have hD2_eq : eval (upd3 v ∘ lowerInitSub 2) (topASub P) = eval v D2p := by
      rw [hb.A_eq, hb.A0_decomp, hb.A1_decomp]
      simp only [map_add, map_mul, eval_X, Function.comp,
        show lowerInitSub 2 (w3Sub 0) = e02V from by decide,
        show lowerInitSub 2 (w3Sub 1) = e12V from by decide,
        show lowerInitSub 2 w23SubB = w0V from by decide, he02, he12, hw0,
        hL_S12 2 (Or.inr (Or.inr rfl)) v hb.A010_dead, hL_S12 2 (Or.inr (Or.inr rfl)) v hb.A001_dead,
        hL_S12 2 (Or.inr (Or.inr rfl)) v hb.A011_dead, hL_S12 2 (Or.inr (Or.inr rfl)) v hA110_dead,
        hL_S12 2 (Or.inr (Or.inr rfl)) v hA101_dead, hL_S12 2 (Or.inr (Or.inr rfl)) v hA111_dead,
        D2p, A0_L2p, A1_L2p, eval_C]
    have hN2_eq : -eval (upd3 v ∘ lowerInitSub 2) (topBSub P) = eval v N2p := by
      rw [hb.B_eq, hb.B1_decomp]
      simp only [map_neg, map_add, map_mul, eval_X, Function.comp,
        show lowerInitSub 2 (w3Sub 0) = e02V from by decide,
        show lowerInitSub 2 (w3Sub 1) = e12V from by decide,
        show lowerInitSub 2 w23SubB = w0V from by decide, he02, he12, hw0,
        hL_S12 2 (Or.inr (Or.inr rfl)) v hb.B110_dead, hL_S12 2 (Or.inr (Or.inr rfl)) v hb.B101_dead,
        hL_S12 2 (Or.inr (Or.inr rfl)) v hb.B111_dead, N2p, B1_L2p, eval_C]; ring
    have hD2_ne : eval v D2p ≠ 0 := by rw [← hD2_eq, ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact hvA2
    have hZ2_eq : lowerZ P id (upd3 v) 2 = eval v N2p / eval v D2p := by
      rw [lowerZ_id_eq hMA, hD2_eq, hN2_eq]
    have hU0_A0 : eval v D2p * eval (upperProf P (upd3 v) 0) (AllZeroHyp.A0 P) = eval v A0_U0p := by
      rw [hb.A0_decomp]; simp only [map_add, map_mul, eval_X,
        upperProf_eq_of_lt_eq P (upd3 v) 0 w23SubB e12V (by decide) (by decide),
        show w3Sub 1 = upSlot 0 2 from by decide, upperProf_upSlot P (upd3 v) (by decide : (2 : Fin 5) ≠ 0),
        he12, hZ2_eq, hU_S12 0 (Or.inl rfl) v hb.A010_dead, hU_S12 0 (Or.inl rfl) v hb.A001_dead,
        hU_S12 0 (Or.inl rfl) v hb.A011_dead, A0_U0p, eval_C]
      field_simp [hD2_ne]; ring
    have hU0_B1 : eval v D2p * eval (upperProf P (upd3 v) 0) (AllZeroHyp.B1 P) = eval v B1_U0p := by
      rw [hb.B1_decomp]; simp only [map_add, map_mul, eval_X,
        upperProf_eq_of_lt_eq P (upd3 v) 0 w23SubB e12V (by decide) (by decide),
        show w3Sub 1 = upSlot 0 2 from by decide, upperProf_upSlot P (upd3 v) (by decide : (2 : Fin 5) ≠ 0),
        he12, hZ2_eq, hU_S12 0 (Or.inl rfl) v hb.B110_dead, hU_S12 0 (Or.inl rfl) v hb.B101_dead,
        hU_S12 0 (Or.inl rfl) v hb.B111_dead, B1_U0p, eval_C]
      field_simp [hD2_ne]; ring
    have hU1_A0 : eval v D2p * eval (upperProf P (upd3 v) 1) (AllZeroHyp.A0 P) = eval v A0_U1p := by
      rw [hb.A0_decomp]; simp only [map_add, map_mul, eval_X,
        upperProf_eq_of_lt_eq P (upd3 v) 1 w23SubB e02V (by decide) (by decide),
        show w3Sub 1 = upSlot 1 2 from by decide, upperProf_upSlot P (upd3 v) (by decide : (2 : Fin 5) ≠ 1),
        he02, hZ2_eq, hU_S12 1 (Or.inr rfl) v hb.A010_dead, hU_S12 1 (Or.inr rfl) v hb.A001_dead,
        hU_S12 1 (Or.inr rfl) v hb.A011_dead, A0_U1p, eval_C]
      field_simp [hD2_ne]; ring
    have hU1_B1 : eval v D2p * eval (upperProf P (upd3 v) 1) (AllZeroHyp.B1 P) = eval v B1_U1p := by
      rw [hb.B1_decomp]; simp only [map_add, map_mul, eval_X,
        upperProf_eq_of_lt_eq P (upd3 v) 1 w23SubB e02V (by decide) (by decide),
        show w3Sub 1 = upSlot 1 2 from by decide, upperProf_upSlot P (upd3 v) (by decide : (2 : Fin 5) ≠ 1),
        he02, hZ2_eq, hU_S12 1 (Or.inr rfl) v hb.B110_dead, hU_S12 1 (Or.inr rfl) v hb.B101_dead,
        hU_S12 1 (Or.inr rfl) v hb.B111_dead, B1_U1p, eval_C]
      field_simp [hD2_ne]; ring
    dsimp only [Phi]; simp only [map_sub, map_mul]
    rw [← hA0_L0_eq, ← hB1_L0_eq, ← hA0_L1_eq, ← hB1_L1_eq, ← hU0_A0, ← hU0_B1, ← hU1_A0, ← hU1_B1]
    change (eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
        eval (upperProf P (upd3 v) 0) (AllZeroHyp.B1 P) * eval (upperProf P (upd3 v) 1) (AllZeroHyp.A0 P) =
      (eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.B1 P) / eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.A0 P)) *
        eval (upperProf P (upd3 v) 0) (AllZeroHyp.A0 P) * eval (upperProf P (upd3 v) 1) (AllZeroHyp.B1 P) at hM1
    field_simp [hvA0_0, hvA0_1] at hM1
    linear_combination -(eval v D2p * eval v D2p) * hM1
  intro x y z
  have h0 := congrArg (MvPolynomial.eval (fun i : Fin 3 ↦ match i with | 0 => x | 1 => y | 2 => z)) hPhi_zero
  dsimp only [Phi, A0_L0p, B1_L0p, A0_L1p, B1_L1p, A0_L2p, B1_L2p, A1_L2p, D2p, N2p, A0_U0p, B1_U0p, A0_U1p, B1_U1p] at h0
  simp only [map_zero, map_sub, map_add, map_mul, map_neg, eval_C, eval_X] at h0
  exact sub_eq_zero.mp h0

/-- **Universal 3-variable `(e02V, e12V, w0V)` cleared `(M2)` (`r = 2`) identity:**
valid for ALL `(x, y, z) ∈ K³` at any generic `a : InitialData 4 K`! -/
theorem clearedM2_xyz_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (a : InitialData 4 K)
    (haA0_0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P) ≠ 0)
    (haA0_1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0)
    (haB1_0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.B1 P) ≠ 0)
    (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
    ∀ x y z : K,
      let A0_L1 := z * eval (a ∘ lowerInitSub 1) (A010 P) + y * eval (a ∘ lowerInitSub 1) (A001 P) +
          z * y * eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P)
      let B1_L1 := z * eval (a ∘ lowerInitSub 1) (B110 P) + y * eval (a ∘ lowerInitSub 1) (B101 P) +
          z * y * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)
      let A0_L2 := z * eval (a ∘ lowerInitSub 2) (A010 P) + y * eval (a ∘ lowerInitSub 2) (A001 P) +
          z * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P)
      let B1_L2 := z * eval (a ∘ lowerInitSub 2) (B110 P) + y * eval (a ∘ lowerInitSub 2) (B101 P) +
          z * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P)
      let A1_L2 := z * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) + y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) +
          z * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P)
      let D2 := A0_L2 + x * A1_L2
      let N2 := -x * B1_L2
      let A0_U1_cl := D2 * x * eval (upperProf P a 1) (A010 P) +
          N2 * (eval (upperProf P a 1) (A001 P) + x * eval (upperProf P a 1) (AllZeroHyp.A011 P))
      let B1_U1_cl := D2 * x * eval (upperProf P a 1) (B110 P) +
          N2 * (eval (upperProf P a 1) (B101 P) + x * eval (upperProf P a 1) (AllZeroHyp.B111 P))
      B1_U1_cl * (A0_L1 * eval (upperProf P a 2) (A010 P) - B1_L1 * eval (upperProf P a 2) (A001 P)) =
        (A0_L1 * eval (upperProf P a 2) (B110 P) - B1_L1 * eval (upperProf P a 2) (B101 P)) * A0_U1_cl := by
  have hMA := hb.cand.multiAffine
  let upd3 : (Fin 3 → K) → InitialData 4 K := fun v ↦
    update (update (update a e02V (v 0)) e12V (v 1)) w0V (v 2)
  let emb3 : MvPolynomial (InitialVertex 4) K →+* MvPolynomial (Fin 3) K :=
    MvPolynomial.eval₂Hom C (fun w ↦
      if w = w0V then X 2 else if w = e12V then X 1 else if w = e02V then X 0 else C (a w))
  have heval_emb3 (q : MvPolynomial (InitialVertex 4) K) (v : Fin 3 → K) :
      eval v (emb3 q) = eval (upd3 v) q := by
    change eval v (eval₂ C _ q) = _
    rw [eval_eval₂]; change eval₂ _ _ _ = eval₂ (RingHom.id K) _ _
    refine eval₂_congr_vars (by ext; simp) fun w _ ↦ ?_
    dsimp only [upd3]
    by_cases hw0 : w = w0V
    · subst hw0; simp
    · by_cases he12 : w = e12V
      · subst he12; simp [hw0]
      · by_cases he02 : w = e02V
        · subst he02; simp [hw0, he12]
        · simp [hw0, he12, he02]
  let A0_L1p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 1) (A010 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 1) (A001 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P))
  let B1_L1p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 1) (B110 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 1) (B101 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P))
  let A0_L2p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 2) (A010 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 2) (A001 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P))
  let B1_L2p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 2) (B110 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 2) (B101 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P))
  let A1_L2p : MvPolynomial (Fin 3) K := X 2 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P)) + X 2 * X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P))
  let D2p : MvPolynomial (Fin 3) K := A0_L2p + X 0 * A1_L2p
  let N2p : MvPolynomial (Fin 3) K := -X 0 * B1_L2p
  let A0_U1p : MvPolynomial (Fin 3) K := D2p * X 0 * C (eval (upperProf P a 1) (A010 P)) +
      N2p * (C (eval (upperProf P a 1) (A001 P)) + X 0 * C (eval (upperProf P a 1) (AllZeroHyp.A011 P)))
  let B1_U1p : MvPolynomial (Fin 3) K := D2p * X 0 * C (eval (upperProf P a 1) (B110 P)) +
      N2p * (C (eval (upperProf P a 1) (B101 P)) + X 0 * C (eval (upperProf P a 1) (AllZeroHyp.B111 P)))
  let Phi : MvPolynomial (Fin 3) K :=
    B1_U1p * (A0_L1p * C (eval (upperProf P a 2) (A010 P)) - B1_L1p * C (eval (upperProf P a 2) (A001 P))) -
    (A0_L1p * C (eval (upperProf P a 2) (B110 P)) - B1_L1p * C (eval (upperProf P a 2) (B101 P))) * A0_U1p
  let G3 : MvPolynomial (Fin 3) K :=
    emb3 (rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
      rename (lowerInitSub 0) (AllZeroHyp.B1 P) *
      lowerA4 (polyFn P) 2 * lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4)
  have hG3_ne : G3 ≠ 0 := by
    intro h0
    let v0 : Fin 3 → K := fun i ↦ match i with | 0 => a e02V | 1 => a e12V | 2 => a w0V
    have hupd0 : upd3 v0 = a := by
      ext w; dsimp only [upd3, v0]
      by_cases hw0 : w = w0V
      · subst hw0; simp
      · by_cases he12 : w = e12V
        · subst he12; simp [hw0]
        · by_cases he02 : w = e02V
          · subst he02; simp [hw0, he12]
          · simp [hw0, he12, he02]
    have hev := congrArg (MvPolynomial.eval v0) h0
    rw [map_zero, heval_emb3, hupd0] at hev
    simp only [map_mul, eval_rename] at hev
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero haA0_0 haA0_1) haB1_0) (haA 2)) (haA 3)) (haA 4) hev
  have hL_S12 (m : Fin 5) (hm : m = 1 ∨ m = 2) (v : Fin 3 → K)
      {Q : MvPolynomial NonTop4 K} (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w23SubB ∉ Q.vars) :
      eval (upd3 v ∘ lowerInitSub m) Q = eval (a ∘ lowerInitSub m) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    dsimp only [Function.comp, upd3]
    have hne : u ≠ w3Sub 0 ∧ u ≠ w3Sub 1 ∧ u ≠ w23SubB :=
      ⟨fun h ↦ hQ.1 (h ▸ hu), fun h ↦ hQ.2.1 (h ▸ hu), fun h ↦ hQ.2.2 (h ▸ hu)⟩
    have hw0_ne : lowerInitSub m u ≠ w0V := fun h ↦ hne.2.2 (lowerInitSub_injective m (h.trans (by rcases hm with rfl | rfl <;> decide)))
    have he12_ne : lowerInitSub m u ≠ e12V := fun h ↦ hne.2.1 (lowerInitSub_injective m (h.trans (by rcases hm with rfl | rfl <;> decide)))
    have he02_ne : lowerInitSub m u ≠ e02V := fun h ↦ by
      rcases hm with rfl | rfl
      · have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) h
        simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb
        have he : e02V.1 1 = true := by decide
        rw [he] at hb; cases hb
      · exact hne.1 (lowerInitSub_injective 2 (h.trans (by decide)))
    simp [update_of_ne hw0_ne, update_of_ne he12_ne, update_of_ne he02_ne]
  have hU_S12 (r : Fin 5) (hr : r = 1 ∨ r = 2) (v : Fin 3 → K)
      {Q : MvPolynomial NonTop4 K} (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w23SubB ∉ Q.vars) :
      eval (upperProf P (upd3 v) r) Q = eval (upperProf P a r) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    have hne : u ≠ w3Sub 0 ∧ u ≠ w3Sub 1 ∧ u ≠ w23SubB :=
      ⟨fun h ↦ hQ.1 (h ▸ hu), fun h ↦ hQ.2.1 (h ▸ hu), fun h ↦ hQ.2.2 (h ▸ hu)⟩
    have hstep (e : InitialVertex 4) (he : e = e02V ∨ e = e12V ∨ e = w0V) (b : InitialData 4 K) (t : K) :
        upperProf P (update b e t) r u = upperProf P b r u := by
      refine upperProf_update_of_avoid hMA (fun hw h' ↦ ?_) (fun hw ↦ ?_) b t
      · rcases hr with rfl | rfl <;> rcases he with rfl | rfl | rfl
        · have hval : Fin.insertNth (α := fun _ ↦ Bool) 1 true u.1 = Fin.insertNth 1 true w23SubB.1 :=
            (congrArg Subtype.val h').trans (by decide)
          exact hne.2.2 (Subtype.ext (insertNth_bool_injective 1 true hval))
        · have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) h'
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb; exact absurd hb (by decide)
        · have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) h'
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb; exact absurd hb (by decide)
        · have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 2) h'
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb; exact absurd hb (by decide)
        · have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 2) h'
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb; exact absurd hb (by decide)
        · have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 2) h'
          simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb; exact absurd hb (by decide)
      · obtain ⟨heq_up, hmr⟩ := eq_upSlot_of_not_lt r u hw
        have hmiss : missCoord (Fin.insertNth r true u.1) = 3 ∨ missCoord (Fin.insertNth r true u.1) = 4 := by
          have hm_ne : missCoord (Fin.insertNth r true u.1) ≠ 0 ∧ missCoord (Fin.insertNth r true u.1) ≠ 1 ∧
              missCoord (Fin.insertNth r true u.1) ≠ 2 := by
            rcases hr with rfl | rfl
            · refine ⟨fun hm0 ↦ hne.1 (heq_up.trans (by rw [hm0]; decide)), hmr,
                fun hm2 ↦ hne.2.1 (heq_up.trans (by rw [hm2]; decide))⟩
            · refine ⟨fun hm0 ↦ hne.1 (heq_up.trans (by rw [hm0]; decide)),
                fun hm1 ↦ hne.2.1 (heq_up.trans (by rw [hm1]; decide)), hmr⟩
          generalize missCoord (Fin.insertNth r true u.1) = k at hm_ne ⊢
          rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) k with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hm_ne.1
          · exact absurd rfl hm_ne.2.1
          · exact absurd rfl hm_ne.2.2
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hmiss with hm | hm <;> rw [hm] <;> rcases he with rfl | rfl | rfl <;> decide
    dsimp only [upd3]
    rw [hstep w0V (Or.inr (Or.inr rfl)), hstep e12V (Or.inr (Or.inl rfl)), hstep e02V (Or.inl rfl)]
  have hPhi_zero : Phi = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG3_ne fun v hv ↦ ?_
    rw [heval_emb3] at hv
    simp only [map_mul, eval_rename] at hv
    have hvA0_0 : eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.A0 P) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))))
    have hvA0_1 : eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))))
    have hvB1_0 : eval (upd3 v ∘ lowerInitSub 0) (AllZeroHyp.B1 P) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))
    have hvA2 : eval (upd3 v) (lowerA4 (polyFn P) 2) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))
    have hvA3 : eval (upd3 v) (lowerA4 (polyFn P) 3) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hv)
    have hvA4 : eval (upd3 v) (lowerA4 (polyFn P) 4) ≠ 0 := right_ne_zero_of_mul hv
    have hvA234 : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval (upd3 v) (lowerA4 (polyFn P) m) ≠ 0 := fun m h0 h1 ↦ by
      rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl h1
      · exact hvA2
      · exact hvA3
      · exact hvA4
    have hM2 := branchIIb_M2 hb.cand hb.hB0 hb.hA000 hb.hB100 hb.hA100 2 (Or.inl rfl) (upd3 v) hvA0_0 hvA0_1 hvB1_0 hvA234
    have he02 : upd3 v e02V = v 0 := by dsimp only [upd3]; simp [update_of_ne (by decide : e02V ≠ w0V), update_of_ne (by decide : e02V ≠ e12V)]
    have he12 : upd3 v e12V = v 1 := by dsimp only [upd3]; simp [update_of_ne (by decide : e12V ≠ w0V)]
    have hw0 : upd3 v w0V = v 2 := by dsimp only [upd3]; simp
    have hA0_L1_eq : eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P) = eval v A0_L1p := by
      rw [hb.A0_decomp]; simp only [map_add, map_mul, eval_X, Function.comp,
        show lowerInitSub 1 w23SubB = w0V from by decide, show lowerInitSub 1 (w3Sub 1) = e12V from by decide,
        hw0, he12, hL_S12 1 (Or.inl rfl) v hb.A010_dead, hL_S12 1 (Or.inl rfl) v hb.A001_dead,
        hL_S12 1 (Or.inl rfl) v hb.A011_dead, A0_L1p, eval_C]
    have hB1_L1_eq : eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) = eval v B1_L1p := by
      rw [hb.B1_decomp]; simp only [map_add, map_mul, eval_X, Function.comp,
        show lowerInitSub 1 w23SubB = w0V from by decide, show lowerInitSub 1 (w3Sub 1) = e12V from by decide,
        hw0, he12, hL_S12 1 (Or.inl rfl) v hb.B110_dead, hL_S12 1 (Or.inl rfl) v hb.B101_dead,
        hL_S12 1 (Or.inl rfl) v hb.B111_dead, B1_L1p, eval_C]
    have hA110_dead : w3Sub 0 ∉ (AllZeroHyp.A110 P).vars ∧ w3Sub 1 ∉ (AllZeroHyp.A110 P).vars ∧ w23SubB ∉ (AllZeroHyp.A110 P).vars :=
      ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))),
       notMem_vars_evalZeroVar _ _, notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A1_deg w23SubB))⟩
    have hA101_dead : w3Sub 0 ∉ (AllZeroHyp.A101 P).vars ∧ w3Sub 1 ∉ (AllZeroHyp.A101 P).vars ∧ w23SubB ∉ (AllZeroHyp.A101 P).vars :=
      ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))),
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A1_deg (w3Sub 1))), notMem_vars_evalZeroVar _ _⟩
    have hA111_dead : w3Sub 0 ∉ (AllZeroHyp.A111 P).vars ∧ w3Sub 1 ∉ (AllZeroHyp.A111 P).vars ∧ w23SubB ∉ (AllZeroHyp.A111 P).vars :=
      ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))),
       notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A1_deg (w3Sub 1))),
       notMem_vars_pderiv_of_degreeOf_le_one (deg_le_one_pd hb.A1_deg (w3Sub 1) w23SubB)⟩
    have hD2_eq : eval (upd3 v ∘ lowerInitSub 2) (topASub P) = eval v D2p := by
      rw [hb.A_eq, hb.A0_decomp, hb.A1_decomp]
      simp only [map_add, map_mul, eval_X, Function.comp,
        show lowerInitSub 2 (w3Sub 0) = e02V from by decide,
        show lowerInitSub 2 (w3Sub 1) = e12V from by decide,
        show lowerInitSub 2 w23SubB = w0V from by decide, he02, he12, hw0,
        hL_S12 2 (Or.inr rfl) v hb.A010_dead, hL_S12 2 (Or.inr rfl) v hb.A001_dead,
        hL_S12 2 (Or.inr rfl) v hb.A011_dead, hL_S12 2 (Or.inr rfl) v hA110_dead,
        hL_S12 2 (Or.inr rfl) v hA101_dead, hL_S12 2 (Or.inr rfl) v hA111_dead,
        D2p, A0_L2p, A1_L2p, eval_C]
    have hN2_eq : -eval (upd3 v ∘ lowerInitSub 2) (topBSub P) = eval v N2p := by
      rw [hb.B_eq, hb.B1_decomp]
      simp only [map_neg, map_add, map_mul, eval_X, Function.comp,
        show lowerInitSub 2 (w3Sub 0) = e02V from by decide,
        show lowerInitSub 2 (w3Sub 1) = e12V from by decide,
        show lowerInitSub 2 w23SubB = w0V from by decide, he02, he12, hw0,
        hL_S12 2 (Or.inr rfl) v hb.B110_dead, hL_S12 2 (Or.inr rfl) v hb.B101_dead,
        hL_S12 2 (Or.inr rfl) v hb.B111_dead, N2p, B1_L2p, eval_C]; ring
    have hD2_ne : eval v D2p ≠ 0 := by rw [← hD2_eq, ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact hvA2
    have hZ2_eq : lowerZ P id (upd3 v) 2 = eval v N2p / eval v D2p := by
      rw [lowerZ_id_eq hMA, hD2_eq, hN2_eq]
    have hU1_A0 : eval v D2p * eval (upperProf P (upd3 v) 1) (AllZeroHyp.A0 P) = eval v A0_U1p := by
      rw [hb.A0_decomp]; simp only [map_add, map_mul, eval_X,
        upperProf_eq_of_lt_eq P (upd3 v) 1 w23SubB e02V (by decide) (by decide),
        show w3Sub 1 = upSlot 1 2 from by decide, upperProf_upSlot P (upd3 v) (by decide : (2 : Fin 5) ≠ 1),
        he02, hZ2_eq, hU_S12 1 (Or.inl rfl) v hb.A010_dead, hU_S12 1 (Or.inl rfl) v hb.A001_dead,
        hU_S12 1 (Or.inl rfl) v hb.A011_dead, A0_U1p, eval_C]
      field_simp [hD2_ne]; ring
    have hU1_B1 : eval v D2p * eval (upperProf P (upd3 v) 1) (AllZeroHyp.B1 P) = eval v B1_U1p := by
      rw [hb.B1_decomp]; simp only [map_add, map_mul, eval_X,
        upperProf_eq_of_lt_eq P (upd3 v) 1 w23SubB e02V (by decide) (by decide),
        show w3Sub 1 = upSlot 1 2 from by decide, upperProf_upSlot P (upd3 v) (by decide : (2 : Fin 5) ≠ 1),
        he02, hZ2_eq, hU_S12 1 (Or.inl rfl) v hb.B110_dead, hU_S12 1 (Or.inl rfl) v hb.B101_dead,
        hU_S12 1 (Or.inl rfl) v hb.B111_dead, B1_U1p, eval_C]
      field_simp [hD2_ne]; ring
    dsimp only [Phi]; simp only [map_sub, map_mul, eval_C]
    rw [← hA0_L1_eq, ← hB1_L1_eq, ← hU1_A0, ← hU1_B1,
      ← hU_S12 2 (Or.inr rfl) v hb.A010_dead, ← hU_S12 2 (Or.inr rfl) v hb.A001_dead,
      ← hU_S12 2 (Or.inr rfl) v hb.B110_dead, ← hU_S12 2 (Or.inr rfl) v hb.B101_dead]
    change eval (upperProf P (upd3 v) 1) (AllZeroHyp.B1 P) *
        (eval (upperProf P (upd3 v) 2) (A010 P) -
          (eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
            eval (upperProf P (upd3 v) 2) (A001 P)) =
      (eval (upperProf P (upd3 v) 2) (B110 P) -
          (eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (upd3 v ∘ lowerInitSub 1) (AllZeroHyp.A0 P)) *
            eval (upperProf P (upd3 v) 2) (B101 P)) *
        eval (upperProf P (upd3 v) 1) (AllZeroHyp.A0 P) at hM2
    field_simp [hvA0_1] at hM2
    linear_combination eval v D2p * hM2
  intro x y z
  have h0 := congrArg (MvPolynomial.eval (fun i : Fin 3 ↦ match i with | 0 => x | 1 => y | 2 => z)) hPhi_zero
  dsimp only [Phi, A0_L1p, B1_L1p, A0_L2p, B1_L2p, A1_L2p, D2p, N2p, A0_U1p, B1_U1p] at h0
  simp only [map_zero, map_sub, map_add, map_mul, map_neg, eval_C, eval_X] at h0
  exact sub_eq_zero.mp h0

/-- Helper: variables of any `{y₀, y₁, w₂₃}`-free polynomial lie in `S12`. -/
private theorem vars_subset_S12_of_dead {Q : MvPolynomial NonTop4 K}
    (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w23SubB ∉ Q.vars) : Q.vars ⊆ S12 := fun v hv ↦ by
  simp only [S12, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun h ↦ hQ.2.2 (h ▸ hv), fun h ↦ hQ.2.1 (h ▸ hv), fun h ↦ hQ.1 (h ▸ hv)⟩

/-- Helper: `A110, A101, A111` are all `{y₀, y₁, w₂₃}`-free. -/
private theorem A1_sub_dead {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    (w3Sub 0 ∉ (AllZeroHyp.A110 P).vars ∧ w3Sub 1 ∉ (AllZeroHyp.A110 P).vars ∧ w23SubB ∉ (AllZeroHyp.A110 P).vars) ∧
    (w3Sub 0 ∉ (AllZeroHyp.A101 P).vars ∧ w3Sub 1 ∉ (AllZeroHyp.A101 P).vars ∧ w23SubB ∉ (AllZeroHyp.A101 P).vars) ∧
    (w3Sub 0 ∉ (AllZeroHyp.A111 P).vars ∧ w3Sub 1 ∉ (AllZeroHyp.A111 P).vars ∧ w23SubB ∉ (AllZeroHyp.A111 P).vars) :=
  ⟨⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hb.cand.multiAffine (w3Sub 0)))),
    notMem_vars_evalZeroVar _ _, notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A1_deg w23SubB))⟩,
   ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hb.cand.multiAffine (w3Sub 0)))),
    notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A1_deg (w3Sub 1))), notMem_vars_evalZeroVar _ _⟩,
   ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hb.cand.multiAffine (w3Sub 0)))),
    notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb.A1_deg (w3Sub 1))),
    notMem_vars_pderiv_of_degreeOf_le_one (deg_le_one_pd hb.A1_deg (w3Sub 1) w23SubB)⟩⟩

/-- Helper: `eval (a ∘ lowerInitSub 2) (rename (shiftS3 1) Q) = eval (upperProf P a 0) Q` for `Q ∈ K[S3]`! -/
private theorem eval_L2_shift1_eq_U0 {P : MvPolynomial (Vertex 4) K} {Q : MvPolynomial NonTop4 K}
    (hQS : Q.vars ⊆ S3) (a : InitialData 4 K) :
    eval (a ∘ lowerInitSub 2) (rename (shiftS3 1) Q) = eval (upperProf P a 0) Q := by
  rw [eval_rename]; refine eval_congr_vars fun v hv ↦ ?_
  have hv3 := hQS hv; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hv3
  rcases hv3 with rfl | rfl | rfl
  · rw [upperProf_eq_of_lt_eq P a 0 bSubB (lowerInitSub 2 (w1Sub 0)) (by decide) (by decide)]; rfl
  · rw [upperProf_eq_of_lt_eq P a 0 (w1Sub 2) (lowerInitSub 2 w02SubB) (by decide) (by decide)]; rfl
  · rw [upperProf_eq_of_lt_eq P a 0 (w1Sub 3) (lowerInitSub 2 w03SubB) (by decide) (by decide)]; rfl

/-- Helper: `eval (a ∘ lowerInitSub 2) (rename (shiftS3 2) Q) = eval (a ∘ lowerInitSub 0) (rename (shiftS3 1) Q)` for `Q ∈ K[S3]`! -/
private theorem eval_L2_shift2_eq_L0_shift1 {Q : MvPolynomial NonTop4 K}
    (hQS : Q.vars ⊆ S3) (a : InitialData 4 K) :
    eval (a ∘ lowerInitSub 2) (rename (shiftS3 2) Q) = eval (a ∘ lowerInitSub 0) (rename (shiftS3 1) Q) := by
  rw [eval_rename, eval_rename]; refine eval_congr_vars fun v hv ↦ ?_
  have hv3 := hQS hv; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hv3
  rcases hv3 with rfl | rfl | rfl <;> exact congrArg a (by decide)

/-- Helper: `eval (a ∘ lowerInitSub 2) (rename (shiftS3 3) Q) = eval (upperProf P a 0) (rename (shiftS3 1) Q)` for `Q ∈ K[S3]`! -/
private theorem eval_L2_shift3_eq_U0_shift1 {P : MvPolynomial (Vertex 4) K} {Q : MvPolynomial NonTop4 K}
    (hQS : Q.vars ⊆ S3) (a : InitialData 4 K) :
    eval (a ∘ lowerInitSub 2) (rename (shiftS3 3) Q) = eval (upperProf P a 0) (rename (shiftS3 1) Q) := by
  rw [eval_rename, eval_rename]; refine eval_congr_vars fun v hv ↦ ?_
  dsimp only [Function.comp]
  have hv3 := hQS hv; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hv3
  rcases hv3 with rfl | rfl | rfl
  · rw [show shiftS3 1 bSubB = w1Sub 0 from by decide,
      upperProf_eq_of_lt_eq P a 0 (w1Sub 0) (lowerInitSub 2 w01SubB) (by decide) (by decide)]; rfl
  · rw [show shiftS3 1 (w1Sub 2) = w02SubB from by decide,
      upperProf_eq_of_lt_eq P a 0 w02SubB (lowerInitSub 2 (w3Sub 3)) (by decide) (by decide)]; rfl
  · rw [show shiftS3 1 (w1Sub 3) = w03SubB from by decide,
      upperProf_eq_of_lt_eq P a 0 w03SubB (lowerInitSub 2 (w3Sub 2)) (by decide) (by decide)]; rfl

/-- Helper: `eval (a ∘ lowerInitSub 2) (rename (shiftS3 2) Q) = eval (upperProf P a 1) Q` for `Q ∈ K[S3]`! -/
private theorem eval_L2_shift2_eq_U1 {P : MvPolynomial (Vertex 4) K} {Q : MvPolynomial NonTop4 K}
    (hQS : Q.vars ⊆ S3) (a : InitialData 4 K) :
    eval (a ∘ lowerInitSub 2) (rename (shiftS3 2) Q) = eval (upperProf P a 1) Q := by
  rw [eval_rename]; refine eval_congr_vars fun v hv ↦ ?_
  have hv3 := hQS hv; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hv3
  rcases hv3 with rfl | rfl | rfl
  · rw [upperProf_eq_of_lt_eq P a 1 bSubB (lowerInitSub 2 (w1Sub 1)) (by decide) (by decide)]; rfl
  · rw [upperProf_eq_of_lt_eq P a 1 (w1Sub 2) (lowerInitSub 2 w12SubB) (by decide) (by decide)]; rfl
  · rw [upperProf_eq_of_lt_eq P a 1 (w1Sub 3) (lowerInitSub 2 w13SubB) (by decide) (by decide)]; rfl

/-- Helper: `eval (a ∘ lowerInitSub 2) (rename (shiftS3 3) Q) = eval (upperProf P a 1) (rename (shiftS3 1) Q)` for `Q ∈ K[S3]`! -/
private theorem eval_L2_shift3_eq_U1_shift1 {P : MvPolynomial (Vertex 4) K} {Q : MvPolynomial NonTop4 K}
    (hQS : Q.vars ⊆ S3) (a : InitialData 4 K) :
    eval (a ∘ lowerInitSub 2) (rename (shiftS3 3) Q) = eval (upperProf P a 1) (rename (shiftS3 1) Q) := by
  rw [eval_rename, eval_rename]; refine eval_congr_vars fun v hv ↦ ?_
  dsimp only [Function.comp]
  have hv3 := hQS hv; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hv3
  rcases hv3 with rfl | rfl | rfl
  · rw [show shiftS3 1 bSubB = w1Sub 0 from by decide,
      upperProf_eq_of_lt_eq P a 1 (w1Sub 0) (lowerInitSub 2 w01SubB) (by decide) (by decide)]; rfl
  · rw [show shiftS3 1 (w1Sub 2) = w02SubB from by decide,
      upperProf_eq_of_lt_eq P a 1 w02SubB (lowerInitSub 2 (w3Sub 3)) (by decide) (by decide)]; rfl
  · rw [show shiftS3 1 (w1Sub 3) = w03SubB from by decide,
      upperProf_eq_of_lt_eq P a 1 w03SubB (lowerInitSub 2 (w3Sub 2)) (by decide) (by decide)]; rfl

/-- Helper: `eval (a ∘ lowerInitSub 0) Q = eval (a ∘ lowerInitSub 1) Q = eval (a ∘ lowerInitSub 2) Q` for `Q ∈ K[S3]`! -/
private theorem eval_L012_eq_of_S3 {Q : MvPolynomial NonTop4 K} (hQS : Q.vars ⊆ S3) (a : InitialData 4 K) :
    eval (a ∘ lowerInitSub 0) Q = eval (a ∘ lowerInitSub 2) Q ∧
    eval (a ∘ lowerInitSub 1) Q = eval (a ∘ lowerInitSub 2) Q := by
  constructor <;> (
    refine eval_congr_vars fun v hv ↦ ?_
    have hv3 := hQS hv; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hv3
    rcases hv3 with rfl | rfl | rfl <;> exact congrArg a (by decide))

/-- Helper: `eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) Q) = eval (a ∘ lowerInitSub 2) (rename (shiftS3 1) Q)` for `Q ∈ K[S3]`! -/
private theorem eval_L1_shift1_eq_L2_shift1 {Q : MvPolynomial NonTop4 K} (hQS : Q.vars ⊆ S3) (a : InitialData 4 K) :
    eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) Q) = eval (a ∘ lowerInitSub 2) (rename (shiftS3 1) Q) := by
  rw [eval_rename, eval_rename]; refine eval_congr_vars fun v hv ↦ ?_
  have hv3 := hQS hv; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hv3
  rcases hv3 with rfl | rfl | rfl <;> exact congrArg a (by decide)

/-- Helper: bilinear identity `∀ y z, c00 + y*c10 + z*c01 + y*z*c11 = 0` over an infinite field `K`
forces `c00 = c10 = c01 = c11 = 0`. -/
private theorem bilinear_eq_zero_coeffs [Infinite K] {c00 c10 c01 c11 : K}
    (h : ∀ y z : K, c00 + y * c10 + z * c01 + y * z * c11 = 0) :
    c00 = 0 ∧ c10 = 0 ∧ c01 = 0 ∧ c11 = 0 := by
  have h00 : c00 = 0 := by simpa using h 0 0
  have h10 : c10 = 0 := by have := h 1 0; rw [h00] at this; linear_combination this
  have h01 : c01 = 0 := by have := h 0 1; rw [h00] at this; linear_combination this
  have h11 : c11 = 0 := by have := h 1 1; rw [h00, h10, h01] at this; linear_combination this
  exact ⟨h00, h10, h01, h11⟩

/-! ## 2. Step 4, Case `mA`: Exact Closed Form `(mA-form)`, Constancy `f = d ∈ K`, and Kill -/

set_option maxHeartbeats 800000 in
/-- **Step 4, Case `mA` Part 1 (`§7.1.1`):** From `(M1)`, `(M1')`, and `(M2)` (`r = 2`),
derives the exact closed form `(mA-form)` in terms of a coprime multiaffine ratio `(p, q)` on `S₃`! -/
private theorem step4_mA_closed_form [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hB110 : B110 P = 0) (hA001 : A001 P = 0) (hFne : B101 P ≠ 0) (hGne : A010 P ≠ 0) :
    let F := B101 P
    let G := A010 P
    ∃ p q : MvPolynomial NonTop4 K,
      (∀ v, p.degreeOf v ≤ 1) ∧ (∀ v, q.degreeOf v ≤ 1) ∧ q ≠ 0 ∧
      p.vars ⊆ S3 ∧ q.vars ⊆ S3 ∧
      (∀ d : MvPolynomial NonTop4 K, d ∣ p → d ∣ q → IsUnit d) ∧
      q * AllZeroHyp.B111 P = p * F ∧
      rename (shiftS3 1) q * AllZeroHyp.A011 P = rename (shiftS3 1) p * G ∧
      rename (shiftS3 2) q * AllZeroHyp.A110 P = rename (shiftS3 2) p * G ∧
      rename (shiftS3 3) q * AllZeroHyp.A101 P = rename (shiftS3 3) p * F ∧
      q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q * AllZeroHyp.A111 P =
        rename (shiftS3 1) q * rename (shiftS3 2) q * p * rename (shiftS3 3) p * F +
        q * rename (shiftS3 3) q * rename (shiftS3 1) p * rename (shiftS3 2) p * G := by
  intro F G
  have hMA := hb.cand.multiAffine
  set b11 := AllZeroHyp.B111 P
  set a11 := AllZeroHyp.A011 P
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  -- Nonzero open guard `G_op` on which `clearedM1_xyz`, `clearedM2_xyz`, `clearedM1'_xyz` all hold + all `F/G` nonzero:
  have hG_op_ne :
      (∏ m : Fin 5, lowerA4 (polyFn P) m) *
      rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
      rename (lowerInitSub 0) (AllZeroHyp.B1 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P) *
      rename (lowerInitSub 0) F * rename (lowerInitSub 1) F * rename (lowerInitSub 2) F *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G * rename (lowerInitSub 2) G *
      clearedUpperEval P 0 F * clearedUpperEval P 1 F * clearedUpperEval P 2 F *
      clearedUpperEval P 0 G * clearedUpperEval P 1 G * clearedUpperEval P 2 G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
          (rename_lowerInitSub_ne_zero 0 hb.hA0ne))
          (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
          (rename_lowerInitSub_ne_zero 0 hb.B1_ne))
          (clearedUpperEval_ne_zero hb.cand 1 hb.A0_deg hb.hA0ne))
          (rename_lowerInitSub_ne_zero 0 hFne))
          (rename_lowerInitSub_ne_zero 1 hFne))
          (rename_lowerInitSub_ne_zero 2 hFne))
          (rename_lowerInitSub_ne_zero 0 hGne))
          (rename_lowerInitSub_ne_zero 1 hGne))
          (rename_lowerInitSub_ne_zero 2 hGne))
          (clearedUpperEval_ne_zero hb.cand 0 hb.B101_deg hFne))
          (clearedUpperEval_ne_zero hb.cand 1 hb.B101_deg hFne))
          (clearedUpperEval_ne_zero hb.cand 2 hb.B101_deg hFne))
          (clearedUpperEval_ne_zero hb.cand 0 hb.A010_deg hGne))
          (clearedUpperEval_ne_zero hb.cand 1 hb.A010_deg hGne))
          (clearedUpperEval_ne_zero hb.cand 2 hb.A010_deg hGne)
  -- Helper: unpack `G_op` at `a` and extract the pointwise identities from `clearedM1`, `clearedM2`, `clearedM1'`!
  have hpoint (a : InitialData 4 K)
      (ha : eval a ((∏ m : Fin 5, lowerA4 (polyFn P) m) *
        rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
        rename (lowerInitSub 0) (AllZeroHyp.B1 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P) *
        rename (lowerInitSub 0) F * rename (lowerInitSub 1) F * rename (lowerInitSub 2) F *
        rename (lowerInitSub 0) G * rename (lowerInitSub 1) G * rename (lowerInitSub 2) G *
        clearedUpperEval P 0 F * clearedUpperEval P 1 F * clearedUpperEval P 2 F *
        clearedUpperEval P 0 G * clearedUpperEval P 1 G * clearedUpperEval P 2 G) ≠ 0) :
      eval (a ∘ lowerInitSub 0) b11 * eval (a ∘ lowerInitSub 1) F =
        eval (a ∘ lowerInitSub 0) F * eval (a ∘ lowerInitSub 1) b11 ∧
      eval (a ∘ lowerInitSub 1) b11 * eval (a ∘ lowerInitSub 2) F =
        eval (a ∘ lowerInitSub 1) F * eval (a ∘ lowerInitSub 2) b11 ∧
      eval (a ∘ lowerInitSub 1) a11 * eval (a ∘ lowerInitSub 2) G =
        eval (a ∘ lowerInitSub 1) G * eval (a ∘ lowerInitSub 2) a11 ∧
      eval (a ∘ lowerInitSub 1) a11 * eval (upperProf P a 0) F =
        eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 0) b11 ∧
      eval (a ∘ lowerInitSub 2) F * eval (upperProf P a 0) F * eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 2) G =
        eval (a ∘ lowerInitSub 2) G * eval (a ∘ lowerInitSub 0) F * eval (upperProf P a 0) G * eval (upperProf P a 2) F ∧
      (∀ x y z : K,
        let A0_L0 := z * (eval (a ∘ lowerInitSub 0) G + x * eval (a ∘ lowerInitSub 0) a11)
        let B1_L0 := x * (eval (a ∘ lowerInitSub 0) F + z * eval (a ∘ lowerInitSub 0) b11)
        let A0_L1 := z * (eval (a ∘ lowerInitSub 1) G + y * eval (a ∘ lowerInitSub 1) a11)
        let B1_L1 := y * (eval (a ∘ lowerInitSub 1) F + z * eval (a ∘ lowerInitSub 1) b11)
        let A0_L2 := z * (eval (a ∘ lowerInitSub 2) G + y * eval (a ∘ lowerInitSub 2) a11)
        let B1_L2 := y * (eval (a ∘ lowerInitSub 2) F + z * eval (a ∘ lowerInitSub 2) b11)
        let A1_L2 := z * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) + y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) +
            z * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P)
        let D2 := A0_L2 + x * A1_L2
        let N2 := -x * B1_L2
        let A0_U0_cl := D2 * y * eval (upperProf P a 0) G + N2 * y * eval (upperProf P a 0) a11
        let B1_U0_cl := N2 * (eval (upperProf P a 0) F + y * eval (upperProf P a 0) b11)
        B1_L0 * A0_L1 * A0_U0_cl * (-B1_L1 * eval (upperProf P a 2) F) =
          B1_L1 * A0_L0 * B1_U0_cl * (A0_L1 * eval (upperProf P a 2) G)) := by
    simp only [map_mul, map_prod, eval_rename, mul_ne_zero_iff] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haA', hA0_0⟩, hA0_1⟩, hB1_0⟩, hclU1A0⟩,
      hFL0⟩, hFL1⟩, hFL2⟩, hGL0⟩, hGL1⟩, hGL2⟩, hclU0F⟩, hclU1F⟩, hclU2F⟩, hclU0G⟩, hclU1G⟩, hclU2G⟩ := ha
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp haA') m (Finset.mem_univ m)
    rw [eval_clearedUpperEval 1 hb.A0_deg a (fun k _ ↦ haA k)] at hclU1A0
    rw [eval_clearedUpperEval 0 hb.B101_deg a (fun k _ ↦ haA k)] at hclU0F
    rw [eval_clearedUpperEval 1 hb.B101_deg a (fun k _ ↦ haA k)] at hclU1F
    rw [eval_clearedUpperEval 2 hb.B101_deg a (fun k _ ↦ haA k)] at hclU2F
    rw [eval_clearedUpperEval 0 hb.A010_deg a (fun k _ ↦ haA k)] at hclU0G
    rw [eval_clearedUpperEval 1 hb.A010_deg a (fun k _ ↦ haA k)] at hclU1G
    rw [eval_clearedUpperEval 2 hb.A010_deg a (fun k _ ↦ haA k)] at hclU2G
    have hU1A0 := right_ne_zero_of_mul hclU1A0
    have hU0F := right_ne_zero_of_mul hclU0F; have hU1F := right_ne_zero_of_mul hclU1F; have hU2F := right_ne_zero_of_mul hclU2F
    have hU0G := right_ne_zero_of_mul hclU0G; have hU1G := right_ne_zero_of_mul hclU1G; have hU2G := right_ne_zero_of_mul hclU2G
    have hM1 := clearedM1_xyz_eq_zero hb a hA0_0 hA0_1 haA
    have hM2 := clearedM2_xyz_eq_zero hb a hA0_0 hA0_1 hB1_0 haA
    have hM1' := hb.clearedM1'_xyz_eq_zero a hA0_0 hA0_1 hB1_0 haA hU1A0
    -- 1. From `hM1` at `O(x^2)`:
    have hM1_bi (y z : K) :
        (eval (a ∘ lowerInitSub 0) F + z * eval (a ∘ lowerInitSub 0) b11) *
          (eval (a ∘ lowerInitSub 1) G + y * eval (a ∘ lowerInitSub 1) a11) *
          eval (upperProf P a 0) G * eval (upperProf P a 1) F =
        (eval (a ∘ lowerInitSub 1) F + z * eval (a ∘ lowerInitSub 1) b11) *
          eval (a ∘ lowerInitSub 0) G * (eval (upperProf P a 0) F + y * eval (upperProf P a 0) b11) *
          eval (upperProf P a 1) G := by
      have hne_yz : ∀ y' z' : K, y' ≠ 0 → z' ≠ 0 →
          (eval (a ∘ lowerInitSub 2) G + y' * eval (a ∘ lowerInitSub 2) a11) ≠ 0 →
          (eval (a ∘ lowerInitSub 2) F + z' * eval (a ∘ lowerInitSub 2) b11) ≠ 0 →
          (eval (a ∘ lowerInitSub 0) F + z' * eval (a ∘ lowerInitSub 0) b11) *
            (eval (a ∘ lowerInitSub 1) G + y' * eval (a ∘ lowerInitSub 1) a11) *
            eval (upperProf P a 0) G * eval (upperProf P a 1) F =
          (eval (a ∘ lowerInitSub 1) F + z' * eval (a ∘ lowerInitSub 1) b11) *
            eval (a ∘ lowerInitSub 0) G * (eval (upperProf P a 0) F + y' * eval (upperProf P a 0) b11) *
            eval (upperProf P a 1) G := by
        intro y' z' hy' hz' hGL2' hFL2'
        -- Define univariate polynomial `P_x(X)` = `M1(X, y', z') / X^2` and evaluate at `X = 0`!
        let P1x : Polynomial K :=
          let A0_L0 := Polynomial.C (z' * eval (a ∘ lowerInitSub 0) G) + Polynomial.C (z' * eval (a ∘ lowerInitSub 0) a11) * Polynomial.X
          let B1_L0' := Polynomial.C (eval (a ∘ lowerInitSub 0) F + z' * eval (a ∘ lowerInitSub 0) b11)
          let A0_L1 := Polynomial.C (z' * (eval (a ∘ lowerInitSub 1) G + y' * eval (a ∘ lowerInitSub 1) a11))
          let B1_L1 := Polynomial.C (y' * (eval (a ∘ lowerInitSub 1) F + z' * eval (a ∘ lowerInitSub 1) b11))
          let A0_L2 := Polynomial.C (z' * (eval (a ∘ lowerInitSub 2) G + y' * eval (a ∘ lowerInitSub 2) a11))
          let B1_L2 := Polynomial.C (y' * (eval (a ∘ lowerInitSub 2) F + z' * eval (a ∘ lowerInitSub 2) b11))
          let A1_L2 := Polynomial.C (z' * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) +
            y' * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) + z' * y' * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P))
          let D2 := A0_L2 + Polynomial.X * A1_L2
          let N2' := -B1_L2
          let A0_U0 := D2 * Polynomial.C (y' * eval (upperProf P a 0) G) + Polynomial.X * N2' * Polynomial.C (y' * eval (upperProf P a 0) a11)
          let B1_U0' := N2' * Polynomial.C (eval (upperProf P a 0) F + y' * eval (upperProf P a 0) b11)
          let A0_U1' := D2 * Polynomial.C (eval (upperProf P a 1) G) + Polynomial.X * N2' * Polynomial.C (eval (upperProf P a 1) a11)
          let B1_U1' := N2' * (Polynomial.C (eval (upperProf P a 1) F) + Polynomial.X * Polynomial.C (eval (upperProf P a 1) b11))
          B1_L0' * A0_L1 * A0_U0 * B1_U1' - B1_L1 * A0_L0 * B1_U0' * A0_U1'
        have hP1x0 : P1x = 0 := poly_eq_zero_of_eval_zero_outside P1x Polynomial.X Polynomial.X_ne_zero fun x hx ↦ by
          have hx0 : x ≠ 0 := by simpa using hx
          have h0 := hM1 x y' z'
          dsimp only at h0; rw [hB110, hA001] at h0; simp only [map_zero, mul_zero, zero_add, add_zero] at h0
          have hfac : x ^ 2 * P1x.eval x = 0 := by
            simp only [P1x, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
              Polynomial.eval_C, Polynomial.eval_X]
            linear_combination h0
          exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hx0)
        have hev0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hP1x0
        simp only [P1x, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero, sub_zero] at hev0
        have hfac : (-y' * y' * z' * z' * (eval (a ∘ lowerInitSub 2) G + y' * eval (a ∘ lowerInitSub 2) a11) *
            (eval (a ∘ lowerInitSub 2) F + z' * eval (a ∘ lowerInitSub 2) b11)) *
            ((eval (a ∘ lowerInitSub 0) F + z' * eval (a ∘ lowerInitSub 0) b11) *
              (eval (a ∘ lowerInitSub 1) G + y' * eval (a ∘ lowerInitSub 1) a11) *
              eval (upperProf P a 0) G * eval (upperProf P a 1) F -
             (eval (a ∘ lowerInitSub 1) F + z' * eval (a ∘ lowerInitSub 1) b11) *
              eval (a ∘ lowerInitSub 0) G * (eval (upperProf P a 0) F + y' * eval (upperProf P a 0) b11) *
              eval (upperProf P a 1) G) = 0 := by linear_combination hev0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hy') hy') hz') hz') hGL2') hFL2'))
      -- Lift from open `(y', z')` to ALL `(y, z)` as a 2-variable polynomial!
      let Q2 : MvPolynomial (Fin 2) K :=
        (C (eval (a ∘ lowerInitSub 0) F) + X 1 * C (eval (a ∘ lowerInitSub 0) b11)) *
          (C (eval (a ∘ lowerInitSub 1) G) + X 0 * C (eval (a ∘ lowerInitSub 1) a11)) *
          C (eval (upperProf P a 0) G * eval (upperProf P a 1) F) -
        (C (eval (a ∘ lowerInitSub 1) F) + X 1 * C (eval (a ∘ lowerInitSub 1) b11)) *
          (C (eval (upperProf P a 0) F) + X 0 * C (eval (upperProf P a 0) b11)) *
          C (eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 1) G)
      let G2 : MvPolynomial (Fin 2) K :=
        X 0 * X 1 * (C (eval (a ∘ lowerInitSub 2) G) + X 0 * C (eval (a ∘ lowerInitSub 2) a11)) *
          (C (eval (a ∘ lowerInitSub 2) F) + X 1 * C (eval (a ∘ lowerInitSub 2) b11))
      have hG2_ne : G2 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
        (fun h0 ↦ hGL2 (by simpa using congrArg (MvPolynomial.eval 0) h0)))
        (fun h0 ↦ hFL2 (by simpa using congrArg (MvPolynomial.eval 0) h0))
      have hQ2_zero : Q2 = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG2_ne fun v hv ↦ by
        simp only [G2, map_mul, map_add, eval_X, eval_C, mul_ne_zero_iff] at hv
        have h1 := hne_yz (v 0) (v 1) hv.1.1.1 hv.1.1.2 hv.1.2 hv.2
        simp only [Q2, map_sub, map_add, map_mul, eval_C, eval_X]; linear_combination h1
      have h0 := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then y else z)) hQ2_zero
      simp only [Q2, map_zero, map_sub, map_add, map_mul, eval_C, eval_X, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h0
      exact sub_eq_zero.mp (by linear_combination h0)
    -- Extract the 3 bilinear coefficients from `hM1_bi`:
    have hM1_c := bilinear_eq_zero_coeffs
      (c00 := eval (a ∘ lowerInitSub 0) F * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 0) G * eval (upperProf P a 1) F -
        eval (a ∘ lowerInitSub 1) F * eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 0) F * eval (upperProf P a 1) G)
      (c10 := eval (a ∘ lowerInitSub 0) F * eval (a ∘ lowerInitSub 1) a11 * eval (upperProf P a 0) G * eval (upperProf P a 1) F -
        eval (a ∘ lowerInitSub 1) F * eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 0) b11 * eval (upperProf P a 1) G)
      (c01 := eval (a ∘ lowerInitSub 0) b11 * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 0) G * eval (upperProf P a 1) F -
        eval (a ∘ lowerInitSub 1) b11 * eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 0) F * eval (upperProf P a 1) G)
      (c11 := eval (a ∘ lowerInitSub 0) b11 * eval (a ∘ lowerInitSub 1) a11 * eval (upperProf P a 0) G * eval (upperProf P a 1) F -
        eval (a ∘ lowerInitSub 1) b11 * eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 0) b11 * eval (upperProf P a 1) G)
      (fun y z ↦ by have h1 := hM1_bi y z; linear_combination h1)
    have hM1_00 : eval (a ∘ lowerInitSub 0) F * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 0) G * eval (upperProf P a 1) F =
        eval (a ∘ lowerInitSub 1) F * eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 0) F * eval (upperProf P a 1) G :=
      sub_eq_zero.mp hM1_c.1
    have hb11_01 : eval (a ∘ lowerInitSub 0) b11 * eval (a ∘ lowerInitSub 1) F =
        eval (a ∘ lowerInitSub 0) F * eval (a ∘ lowerInitSub 1) b11 := by
      have hfac : eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 0) G * eval (upperProf P a 1) F *
          (eval (a ∘ lowerInitSub 0) b11 * eval (a ∘ lowerInitSub 1) F -
           eval (a ∘ lowerInitSub 0) F * eval (a ∘ lowerInitSub 1) b11) = 0 := by
        linear_combination eval (a ∘ lowerInitSub 1) F * hM1_c.2.2.1 - eval (a ∘ lowerInitSub 1) b11 * hM1_c.1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hGL1 hU0G) hU1F))
    have ha11_L1_U0 : eval (a ∘ lowerInitSub 1) a11 * eval (upperProf P a 0) F =
        eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 0) b11 := by
      have hfac : eval (a ∘ lowerInitSub 0) F * eval (upperProf P a 0) G * eval (upperProf P a 1) F *
          (eval (a ∘ lowerInitSub 1) a11 * eval (upperProf P a 0) F -
           eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 0) b11) = 0 := by
        linear_combination eval (upperProf P a 0) F * hM1_c.2.1 - eval (upperProf P a 0) b11 * hM1_c.1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hFL0 hU0G) hU1F))
    -- 2. From `hM2` at `O(x^1)`:
    have hM2_bi (y z : K) :
        (eval (a ∘ lowerInitSub 2) F + z * eval (a ∘ lowerInitSub 2) b11) *
          (eval (a ∘ lowerInitSub 1) G + y * eval (a ∘ lowerInitSub 1) a11) *
          eval (upperProf P a 1) F * eval (upperProf P a 2) G =
        (eval (a ∘ lowerInitSub 2) G + y * eval (a ∘ lowerInitSub 2) a11) *
          (eval (a ∘ lowerInitSub 1) F + z * eval (a ∘ lowerInitSub 1) b11) *
          eval (upperProf P a 1) G * eval (upperProf P a 2) F := by
      let P2x : Polynomial K :=
        let A0_L1 := Polynomial.C (z * (eval (a ∘ lowerInitSub 1) G + y * eval (a ∘ lowerInitSub 1) a11))
        let B1_L1 := Polynomial.C (y * (eval (a ∘ lowerInitSub 1) F + z * eval (a ∘ lowerInitSub 1) b11))
        let A0_L2 := Polynomial.C (z * (eval (a ∘ lowerInitSub 2) G + y * eval (a ∘ lowerInitSub 2) a11))
        let B1_L2 := Polynomial.C (y * (eval (a ∘ lowerInitSub 2) F + z * eval (a ∘ lowerInitSub 2) b11))
        let A1_L2 := Polynomial.C (z * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) +
          y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) + z * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P))
        let D2 := A0_L2 + Polynomial.X * A1_L2
        let N2' := -B1_L2
        let A0_U1' := D2 * Polynomial.C (eval (upperProf P a 1) G) + Polynomial.X * N2' * Polynomial.C (eval (upperProf P a 1) a11)
        let B1_U1' := N2' * (Polynomial.C (eval (upperProf P a 1) F) + Polynomial.X * Polynomial.C (eval (upperProf P a 1) b11))
        B1_U1' * (A0_L1 * Polynomial.C (eval (upperProf P a 2) G)) -
        (-B1_L1 * Polynomial.C (eval (upperProf P a 2) F)) * A0_U1'
      have hP2x0 : P2x = 0 := poly_eq_zero_of_eval_zero_outside P2x Polynomial.X Polynomial.X_ne_zero fun x hx ↦ by
        have hx0 : x ≠ 0 := by simpa using hx
        have h0 := hM2 x y z
        dsimp only at h0; rw [hB110, hA001] at h0; simp only [map_zero, mul_zero, zero_add, add_zero] at h0
        have hfac : x * P2x.eval x = 0 := by
          simp only [P2x, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
            Polynomial.eval_C, Polynomial.eval_X]
          linear_combination h0
        exact (mul_eq_zero.mp hfac).resolve_left hx0
      have hev0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hP2x0
      simp only [P2x, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero, sub_zero] at hev0
      -- Cancel `y * z`:
      let Q2 : MvPolynomial (Fin 2) K :=
        (C (eval (a ∘ lowerInitSub 2) F) + X 1 * C (eval (a ∘ lowerInitSub 2) b11)) *
          (C (eval (a ∘ lowerInitSub 1) G) + X 0 * C (eval (a ∘ lowerInitSub 1) a11)) *
          C (eval (upperProf P a 1) F * eval (upperProf P a 2) G) -
        (C (eval (a ∘ lowerInitSub 2) G) + X 0 * C (eval (a ∘ lowerInitSub 2) a11)) *
          (C (eval (a ∘ lowerInitSub 1) F) + X 1 * C (eval (a ∘ lowerInitSub 1) b11)) *
          C (eval (upperProf P a 1) G * eval (upperProf P a 2) F)
      -- Wait: `hev0` already holds for EVERY `(y, z)`, so we just cancel `y * z` on `y ≠ 0, z ≠ 0`!
      have hQ2_0 : Q2 = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero (X_ne_zero (0 : Fin 2)) (X_ne_zero 1)) fun v hv ↦ by
        simp only [map_mul, eval_X, mul_ne_zero_iff] at hv
        -- Re-run the `P2x` check at `v 0, v 1`:
        let P2v : Polynomial K :=
          let A0_L1 := Polynomial.C (v 1 * (eval (a ∘ lowerInitSub 1) G + v 0 * eval (a ∘ lowerInitSub 1) a11))
          let B1_L1 := Polynomial.C (v 0 * (eval (a ∘ lowerInitSub 1) F + v 1 * eval (a ∘ lowerInitSub 1) b11))
          let A0_L2 := Polynomial.C (v 1 * (eval (a ∘ lowerInitSub 2) G + v 0 * eval (a ∘ lowerInitSub 2) a11))
          let B1_L2 := Polynomial.C (v 0 * (eval (a ∘ lowerInitSub 2) F + v 1 * eval (a ∘ lowerInitSub 2) b11))
          let A1_L2 := Polynomial.C (v 1 * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) +
            v 0 * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) + v 1 * v 0 * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P))
          let D2 := A0_L2 + Polynomial.X * A1_L2
          let N2' := -B1_L2
          let A0_U1' := D2 * Polynomial.C (eval (upperProf P a 1) G) + Polynomial.X * N2' * Polynomial.C (eval (upperProf P a 1) a11)
          let B1_U1' := N2' * (Polynomial.C (eval (upperProf P a 1) F) + Polynomial.X * Polynomial.C (eval (upperProf P a 1) b11))
          B1_U1' * (A0_L1 * Polynomial.C (eval (upperProf P a 2) G)) -
          (-B1_L1 * Polynomial.C (eval (upperProf P a 2) F)) * A0_U1'
        have hP2v0 : P2v = 0 := poly_eq_zero_of_eval_zero_outside P2v Polynomial.X Polynomial.X_ne_zero fun x hx ↦ by
          have hx0 : x ≠ 0 := by simpa using hx
          have h0 := hM2 x (v 0) (v 1)
          dsimp only at h0; rw [hB110, hA001] at h0; simp only [map_zero, mul_zero, zero_add, add_zero] at h0
          have hfac : x * P2v.eval x = 0 := by
            simp only [P2v, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
              Polynomial.eval_C, Polynomial.eval_X]
            linear_combination h0
          exact (mul_eq_zero.mp hfac).resolve_left hx0
        have hev := congrArg (fun p : Polynomial K ↦ p.eval 0) hP2v0
        simp only [P2v, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero, sub_zero] at hev
        have hfac : (-v 0 * v 1) * eval v Q2 = 0 := by
          simp only [Q2, map_sub, map_add, map_mul, eval_C, eval_X]; linear_combination hev
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (neg_ne_zero.mpr hv.1) hv.2)
      have h0 := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then y else z)) hQ2_0
      simp only [Q2, map_zero, map_sub, map_add, map_mul, eval_C, eval_X, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h0
      exact sub_eq_zero.mp (by linear_combination h0)
    have hM2_c := bilinear_eq_zero_coeffs
      (c00 := eval (a ∘ lowerInitSub 2) F * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 1) F * eval (upperProf P a 2) G -
        eval (a ∘ lowerInitSub 2) G * eval (a ∘ lowerInitSub 1) F * eval (upperProf P a 1) G * eval (upperProf P a 2) F)
      (c10 := eval (a ∘ lowerInitSub 2) F * eval (a ∘ lowerInitSub 1) a11 * eval (upperProf P a 1) F * eval (upperProf P a 2) G -
        eval (a ∘ lowerInitSub 2) a11 * eval (a ∘ lowerInitSub 1) F * eval (upperProf P a 1) G * eval (upperProf P a 2) F)
      (c01 := eval (a ∘ lowerInitSub 2) b11 * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 1) F * eval (upperProf P a 2) G -
        eval (a ∘ lowerInitSub 2) G * eval (a ∘ lowerInitSub 1) b11 * eval (upperProf P a 1) G * eval (upperProf P a 2) F)
      (c11 := eval (a ∘ lowerInitSub 2) b11 * eval (a ∘ lowerInitSub 1) a11 * eval (upperProf P a 1) F * eval (upperProf P a 2) G -
        eval (a ∘ lowerInitSub 2) a11 * eval (a ∘ lowerInitSub 1) b11 * eval (upperProf P a 1) G * eval (upperProf P a 2) F)
      (fun y z ↦ by have h1 := hM2_bi y z; linear_combination h1)
    have hb11_12 : eval (a ∘ lowerInitSub 1) b11 * eval (a ∘ lowerInitSub 2) F =
        eval (a ∘ lowerInitSub 1) F * eval (a ∘ lowerInitSub 2) b11 := by
      have hfac : eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 1) F * eval (upperProf P a 2) G *
          (eval (a ∘ lowerInitSub 1) b11 * eval (a ∘ lowerInitSub 2) F -
           eval (a ∘ lowerInitSub 1) F * eval (a ∘ lowerInitSub 2) b11) = 0 := by
        linear_combination eval (a ∘ lowerInitSub 1) b11 * hM2_c.1 - eval (a ∘ lowerInitSub 1) F * hM2_c.2.2.1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hGL1 hU1F) hU2G))
    have ha11_12 : eval (a ∘ lowerInitSub 1) a11 * eval (a ∘ lowerInitSub 2) G =
        eval (a ∘ lowerInitSub 1) G * eval (a ∘ lowerInitSub 2) a11 := by
      have hfac : eval (a ∘ lowerInitSub 2) F * eval (upperProf P a 1) F * eval (upperProf P a 2) G *
          (eval (a ∘ lowerInitSub 1) a11 * eval (a ∘ lowerInitSub 2) G -
           eval (a ∘ lowerInitSub 1) G * eval (a ∘ lowerInitSub 2) a11) = 0 := by
        linear_combination eval (a ∘ lowerInitSub 2) G * hM2_c.2.1 - eval (a ∘ lowerInitSub 2) a11 * hM2_c.1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hFL2 hU1F) hU2G))
    -- Combine `hM1_00` and `hM2_c.1` to get `F(L₂) F(U₀) G(L₀) G(U₂) = G(L₂) F(L₀) G(U₀) F(U₂)`:
    have hFG_02 : eval (a ∘ lowerInitSub 2) F * eval (upperProf P a 0) F * eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 2) G =
        eval (a ∘ lowerInitSub 2) G * eval (a ∘ lowerInitSub 0) F * eval (upperProf P a 0) G * eval (upperProf P a 2) F := by
      have hfac : eval (a ∘ lowerInitSub 1) F * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 1) F * eval (upperProf P a 1) G *
          (eval (a ∘ lowerInitSub 2) F * eval (upperProf P a 0) F * eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 2) G -
           eval (a ∘ lowerInitSub 2) G * eval (a ∘ lowerInitSub 0) F * eval (upperProf P a 0) G * eval (upperProf P a 2) F) = 0 := by
        linear_combination eval (a ∘ lowerInitSub 1) F * eval (upperProf P a 0) F * eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 1) G * hM2_c.1 -
          eval (a ∘ lowerInitSub 2) G * eval (upperProf P a 2) F * eval (a ∘ lowerInitSub 1) F * eval (upperProf P a 1) G * (sub_eq_zero.mpr hM1_00)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hFL1 hGL1) hU1F) hU1G))
    refine ⟨hb11_01, hb11_12, ha11_12, ha11_L1_U0, hFG_02, fun x y z ↦ ?_⟩
    have h0 := hM1' x y z
    dsimp only at h0; rw [hB110, hA001] at h0; simp only [map_zero, mul_zero, zero_add, add_zero] at h0
    linear_combination h0
  -- Step 1: Promote `b11(L₀) F(L₁) = F(L₀) b11(L₁)` and `b11(L₁) F(L₂) = F(L₁) b11(L₂)` to polynomial identities and apply `exists_coprime_ratio_S3`!
  have hb01_poly : rename (lowerInitSub 0) b11 * rename (lowerInitSub 1) F =
      rename (lowerInitSub 0) F * rename (lowerInitSub 1) b11 := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_op_ne fun a ha ↦ ?_)
    simp only [map_sub, map_mul, eval_rename]; exact sub_eq_zero.mpr (hpoint a ha).1
  have hb12_poly : rename (lowerInitSub 1) b11 * rename (lowerInitSub 2) F =
      rename (lowerInitSub 1) F * rename (lowerInitSub 2) b11 := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_op_ne fun a ha ↦ ?_)
    simp only [map_sub, map_mul, eval_rename]; exact sub_eq_zero.mpr (hpoint a ha).2.1
  obtain ⟨p, q, hpd, hqd, hqne, hpS, hqS, hqb11, hcop⟩ :=
    exists_coprime_ratio_S3 hb.B111_deg hb.B101_deg hFne
      (vars_subset_S12_of_dead hb.B111_dead) (vars_subset_S12_of_dead hb.B101_dead) hb01_poly hb12_poly
  let p1 := rename (shiftS3 1) p; let q1 := rename (shiftS3 1) q
  let p2 := rename (shiftS3 2) p; let q2 := rename (shiftS3 2) q
  let p3 := rename (shiftS3 3) p; let q3 := rename (shiftS3 3) q
  -- Step 2: Prove `q₁ * a11 = p₁ * G`!
  have hq1_a11 : q1 * a11 = p1 * G := by
    have hren : rename (lowerInitSub 2) (q1 * a11 - p1 * G) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_op_ne fun a ha ↦ ?_
      have hpt := hpoint a ha
      have ha' := ha; simp only [map_mul, map_prod, eval_rename, mul_ne_zero_iff] at ha'
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
        (Finset.prod_ne_zero_iff.mp ha'.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) m (Finset.mem_univ m)
      have hGL1 := ha'.1.1.1.1.1.1.1.2
      have hclU0F := ha'.1.1.1.1.1.2; rw [eval_clearedUpperEval 0 hb.B101_deg a (fun k _ ↦ haA k)] at hclU0F
      have hU0F := right_ne_zero_of_mul hclU0F
      have hU0_qb : eval (upperProf P a 0) q * eval (upperProf P a 0) b11 =
          eval (upperProf P a 0) p * eval (upperProf P a 0) F := by
        simpa [map_mul] using congrArg (MvPolynomial.eval (upperProf P a 0)) hqb11
      rw [eval_rename, map_sub, map_mul, map_mul, eval_L2_shift1_eq_U0 hqS a, eval_L2_shift1_eq_U0 hpS a]
      have hfac : eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 0) F *
          (eval (upperProf P a 0) q * eval (a ∘ lowerInitSub 2) a11 -
           eval (upperProf P a 0) p * eval (a ∘ lowerInitSub 2) G) = 0 := by
        linear_combination eval (upperProf P a 0) q * eval (upperProf P a 0) F * (-hpt.2.2.1) +
          eval (upperProf P a 0) q * eval (a ∘ lowerInitSub 2) G * hpt.2.2.2.1 +
          eval (a ∘ lowerInitSub 1) G * eval (a ∘ lowerInitSub 2) G * hU0_qb
      exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hGL1 hU0F)
    exact sub_eq_zero.mp (MvPolynomial.rename_injective _ (lowerInitSub_injective 2) (by simpa using hren))
  -- Step 3: Extract `O(x^2)` of `clearedM1'` to prove `q₂ A₁,₁₀ = p₂ G`, `q₃ A₁,₀₁ = p₃ F`, and `q q₁ q₂ q₃ A₁,₁₁ = ...`!
  have hq0_ne := rename_lowerInitSub_ne_zero 2 hqne
  have hq1_ne := rename_lowerInitSub_ne_zero 2 (rename_shiftS3_ne_zero 1 hqS hqne)
  have hq2_ne := rename_lowerInitSub_ne_zero 2 (rename_shiftS3_ne_zero 2 hqS hqne)
  have hq3_ne := rename_lowerInitSub_ne_zero 2 (rename_shiftS3_ne_zero 3 hqS hqne)
  have hG_op2_ne := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hG_op_ne hq0_ne) hq1_ne) hq2_ne) hq3_ne
  have hA1_pt (a : InitialData 4 K)
      (ha : eval a (((∏ m : Fin 5, lowerA4 (polyFn P) m) *
        rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
        rename (lowerInitSub 0) (AllZeroHyp.B1 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P) *
        rename (lowerInitSub 0) F * rename (lowerInitSub 1) F * rename (lowerInitSub 2) F *
        rename (lowerInitSub 0) G * rename (lowerInitSub 1) G * rename (lowerInitSub 2) G *
        clearedUpperEval P 0 F * clearedUpperEval P 1 F * clearedUpperEval P 2 F *
        clearedUpperEval P 0 G * clearedUpperEval P 1 G * clearedUpperEval P 2 G) *
        rename (lowerInitSub 2) q * rename (lowerInitSub 2) q1 *
        rename (lowerInitSub 2) q2 * rename (lowerInitSub 2) q3) ≠ 0) :
      eval (a ∘ lowerInitSub 2) q2 * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) =
        eval (a ∘ lowerInitSub 2) p2 * eval (a ∘ lowerInitSub 2) G ∧
      eval (a ∘ lowerInitSub 2) q3 * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) =
        eval (a ∘ lowerInitSub 2) p3 * eval (a ∘ lowerInitSub 2) F ∧
      eval (a ∘ lowerInitSub 2) q * eval (a ∘ lowerInitSub 2) q1 *
        eval (a ∘ lowerInitSub 2) q2 * eval (a ∘ lowerInitSub 2) q3 * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P) =
      eval (a ∘ lowerInitSub 2) q1 * eval (a ∘ lowerInitSub 2) q2 *
        eval (a ∘ lowerInitSub 2) p * eval (a ∘ lowerInitSub 2) p3 * eval (a ∘ lowerInitSub 2) F +
      eval (a ∘ lowerInitSub 2) q * eval (a ∘ lowerInitSub 2) q3 *
        eval (a ∘ lowerInitSub 2) p1 * eval (a ∘ lowerInitSub 2) p2 * eval (a ∘ lowerInitSub 2) G := by
    rw [map_mul, map_mul, map_mul, map_mul] at ha
    have ha_op : eval a ((∏ m : Fin 5, lowerA4 (polyFn P) m) *
        rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
        rename (lowerInitSub 0) (AllZeroHyp.B1 P) * clearedUpperEval P 1 (AllZeroHyp.A0 P) *
        rename (lowerInitSub 0) F * rename (lowerInitSub 1) F * rename (lowerInitSub 2) F *
        rename (lowerInitSub 0) G * rename (lowerInitSub 1) G * rename (lowerInitSub 2) G *
        clearedUpperEval P 0 F * clearedUpperEval P 1 F * clearedUpperEval P 2 F *
        clearedUpperEval P 0 G * clearedUpperEval P 1 G * clearedUpperEval P 2 G) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have hq0v : eval (a ∘ lowerInitSub 2) q ≠ 0 := by
      rw [← eval_rename]; exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have hq1v : eval (a ∘ lowerInitSub 2) q1 ≠ 0 := by
      rw [← eval_rename]; exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
    have hq2v : eval (a ∘ lowerInitSub 2) q2 ≠ 0 := by
      rw [← eval_rename]; exact right_ne_zero_of_mul (left_ne_zero_of_mul ha)
    have hq3v : eval (a ∘ lowerInitSub 2) q3 ≠ 0 := by
      rw [← eval_rename]; exact right_ne_zero_of_mul ha
    have hpt := hpoint a ha_op
    have ha' := ha_op; simp only [map_mul, map_prod, eval_rename, mul_ne_zero_iff] at ha'
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp ha'.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) m (Finset.mem_univ m)
    have hFL0 := ha'.1.1.1.1.1.1.1.1.1.1.1.2
    have hFL2 := ha'.1.1.1.1.1.1.1.1.1.2
    have hGL0 := ha'.1.1.1.1.1.1.1.1.2
    have hGL2 := ha'.1.1.1.1.1.1.2
    have hclU0F := ha'.1.1.1.1.1.2; rw [eval_clearedUpperEval 0 hb.B101_deg a (fun k _ ↦ haA k)] at hclU0F
    have hclU0G := ha'.1.1.2; rw [eval_clearedUpperEval 0 hb.A010_deg a (fun k _ ↦ haA k)] at hclU0G
    have hclU2G := ha'.2; rw [eval_clearedUpperEval 2 hb.A010_deg a (fun k _ ↦ haA k)] at hclU2G
    have hU0F : eval (upperProf P a 0) F ≠ 0 := right_ne_zero_of_mul hclU0F
    have hU0G : eval (upperProf P a 0) G ≠ 0 := right_ne_zero_of_mul hclU0G
    have hU2G : eval (upperProf P a 2) G ≠ 0 := right_ne_zero_of_mul hclU2G
    -- Write the 4 rational ratios `d0, d1, d2, d3` at `L₂`:
    let d0 := eval (a ∘ lowerInitSub 2) p / eval (a ∘ lowerInitSub 2) q
    let d1 := eval (a ∘ lowerInitSub 2) p1 / eval (a ∘ lowerInitSub 2) q1
    let d2 := eval (a ∘ lowerInitSub 2) p2 / eval (a ∘ lowerInitSub 2) q2
    let d3 := eval (a ∘ lowerInitSub 2) p3 / eval (a ∘ lowerInitSub 2) q3
    -- Express every `b11, a11` at `L₀, L₁, L₂, U₀` via `d0, d1, d2, d3`!
    have hb_L0 : eval (a ∘ lowerInitSub 0) b11 = d0 * eval (a ∘ lowerInitSub 0) F := by
      have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 0)) hqb11
      simp only [map_mul, (eval_L012_eq_of_S3 hqS a).1, (eval_L012_eq_of_S3 hpS a).1] at h1
      dsimp only [d0]; field_simp [hq0v]; linear_combination h1
    have hb_L2 : eval (a ∘ lowerInitSub 2) b11 = d0 * eval (a ∘ lowerInitSub 2) F := by
      have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 2)) hqb11
      simp only [map_mul] at h1; dsimp only [d0]; field_simp [hq0v]; linear_combination h1
    have hb_U0 : eval (upperProf P a 0) b11 = d1 * eval (upperProf P a 0) F := by
      have h1 := congrArg (MvPolynomial.eval (upperProf P a 0)) hqb11
      simp only [map_mul, ← eval_L2_shift1_eq_U0 hqS a, ← eval_L2_shift1_eq_U0 hpS a] at h1
      dsimp only [d1, p1, q1] at hq1v ⊢; field_simp [hq1v]; linear_combination h1
    have ha_L2 : eval (a ∘ lowerInitSub 2) a11 = d1 * eval (a ∘ lowerInitSub 2) G := by
      have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 2)) hq1_a11
      simp only [map_mul] at h1; dsimp only [d1]; field_simp [hq1v]; linear_combination h1
    have ha_L0 : eval (a ∘ lowerInitSub 0) a11 = d2 * eval (a ∘ lowerInitSub 0) G := by
      have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 0)) hq1_a11
      simp only [q1, p1, map_mul, ← eval_L2_shift2_eq_L0_shift1 hqS a, ← eval_L2_shift2_eq_L0_shift1 hpS a] at h1
      dsimp only [d2, p2, q2] at hq2v ⊢; field_simp [hq2v]; linear_combination h1
    have ha_U0 : eval (upperProf P a 0) a11 = d3 * eval (upperProf P a 0) G := by
      have h1 := congrArg (MvPolynomial.eval (upperProf P a 0)) hq1_a11
      simp only [q1, p1, map_mul, ← eval_L2_shift3_eq_U0_shift1 hqS a, ← eval_L2_shift3_eq_U0_shift1 hpS a] at h1
      dsimp only [d3, p3, q3] at hq3v ⊢; field_simp [hq3v]; linear_combination h1
    have hFU2 : eval (upperProf P a 2) F =
        eval (a ∘ lowerInitSub 2) F * eval (upperProf P a 0) F * eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 2) G /
        (eval (a ∘ lowerInitSub 2) G * eval (a ∘ lowerInitSub 0) F * eval (upperProf P a 0) G) := by
      field_simp [hGL2, hFL0, hU0G]; linear_combination -hpt.2.2.2.2.1
    -- For every `(y, z)`, extract `[x^2]` of `clearedM1'` (after substituting `hb_L0..ha_U0, hFU2`!):
    have hbi (y z : K) :
        y * (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) - d3 * eval (a ∘ lowerInitSub 2) F) +
        z * (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) - d2 * eval (a ∘ lowerInitSub 2) G) +
        y * z * (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P) - d0 * d3 * eval (a ∘ lowerInitSub 2) F -
          d1 * d2 * eval (a ∘ lowerInitSub 2) G) = 0 := by
      -- First prove on open `(y, z)` where `y ≠ 0, z ≠ 0, 1 + d0 z ≠ 0, G(L₁) + y a11(L₁) ≠ 0, F(L₁) + z b11(L₁) ≠ 0`:
      let Q2 : MvPolynomial (Fin 2) K :=
        X 0 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) - d3 * eval (a ∘ lowerInitSub 2) F) +
        X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) - d2 * eval (a ∘ lowerInitSub 2) G) +
        X 0 * X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P) - d0 * d3 * eval (a ∘ lowerInitSub 2) F -
          d1 * d2 * eval (a ∘ lowerInitSub 2) G)
      let G2 : MvPolynomial (Fin 2) K :=
        X 0 * X 1 * (1 + C d0 * X 1) *
          (C (eval (a ∘ lowerInitSub 1) G) + X 0 * C (eval (a ∘ lowerInitSub 1) a11)) *
          (C (eval (a ∘ lowerInitSub 1) F) + X 1 * C (eval (a ∘ lowerInitSub 1) b11))
      have hG2_ne : G2 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
        (fun h0 ↦ by simpa using congrArg (MvPolynomial.eval 0) h0))
        (fun h0 ↦ ha'.1.1.1.1.1.1.1.2 (by simpa using congrArg (MvPolynomial.eval 0) h0)))
        (fun h0 ↦ ha'.1.1.1.1.1.1.1.1.1.1.2 (by simpa using congrArg (MvPolynomial.eval 0) h0))
      have hQ2_0 : Q2 = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG2_ne fun v hv ↦ by
        simp only [G2, map_mul, map_add, map_one, eval_X, eval_C, mul_ne_zero_iff] at hv
        obtain ⟨⟨⟨⟨hv0, hv1⟩, h1d0⟩, hGL1v⟩, hFL1v⟩ := hv
        -- Form the polynomial `M1'(X, v 0, v 1)` in `X`, which is divisible by `X^2`!
        let c0 : K := eval (a ∘ lowerInitSub 2) F * eval (upperProf P a 0) F * eval (upperProf P a 2) G *
          (eval (a ∘ lowerInitSub 1) G + v 0 * eval (a ∘ lowerInitSub 1) a11) *
          (eval (a ∘ lowerInitSub 1) F + v 1 * eval (a ∘ lowerInitSub 1) b11) *
          v 0 ^ 2 * v 1 ^ 2 * (1 + d0 * v 1)
        let Px : Polynomial K :=
          let A0_L0 := Polynomial.C (v 1 * eval (a ∘ lowerInitSub 0) G) + Polynomial.C (v 1 * d2 * eval (a ∘ lowerInitSub 0) G) * Polynomial.X
          let B1_L0' := Polynomial.C (eval (a ∘ lowerInitSub 0) F * (1 + d0 * v 1))
          let A0_L1 := Polynomial.C (v 1 * (eval (a ∘ lowerInitSub 1) G + v 0 * eval (a ∘ lowerInitSub 1) a11))
          let B1_L1 := Polynomial.C (v 0 * (eval (a ∘ lowerInitSub 1) F + v 1 * eval (a ∘ lowerInitSub 1) b11))
          let A0_L2 := Polynomial.C (v 1 * eval (a ∘ lowerInitSub 2) G * (1 + d1 * v 0))
          let B1_L2 := Polynomial.C (v 0 * eval (a ∘ lowerInitSub 2) F * (1 + d0 * v 1))
          let A1_L2 := Polynomial.C (v 1 * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) +
            v 0 * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) + v 1 * v 0 * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P))
          let D2 := A0_L2 + Polynomial.X * A1_L2
          let N2 := -Polynomial.X * B1_L2
          let A0_U0 := D2 * Polynomial.C (v 0 * eval (upperProf P a 0) G) + N2 * Polynomial.C (v 0 * d3 * eval (upperProf P a 0) G)
          let B1_U0' := (-B1_L2) * Polynomial.C (eval (upperProf P a 0) F * (1 + d1 * v 0))
          B1_L0' * A0_L1 * A0_U0 * (-B1_L1 * Polynomial.C (eval (upperProf P a 2) F)) -
          B1_L1 * A0_L0 * B1_U0' * (A0_L1 * Polynomial.C (eval (upperProf P a 2) G))
        have hPx0 : Px = 0 := poly_eq_zero_of_eval_zero_outside Px Polynomial.X Polynomial.X_ne_zero fun x hx ↦ by
          have hx0 : x ≠ 0 := by simpa using hx
          have h0 := hpt.2.2.2.2.2 x (v 0) (v 1)
          dsimp only at h0
          rw [hb_L0, hb_L2, hb_U0, ha_L2, ha_L0, ha_U0] at h0
          have hfac : x * Px.eval x = 0 := by
            simp only [Px, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
              Polynomial.eval_C, Polynomial.eval_X]
            linear_combination h0
          exact (mul_eq_zero.mp hfac).resolve_left hx0
        -- Extract `[X^1]` of `Px` (which is `[x^2]` of `M1'`!):
        have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) hPx0
        have hFU2_ne : eval (upperProf P a 2) F ≠ 0 := by
          have hclU2F := ha'.1.1.1.2; rw [eval_clearedUpperEval 2 hb.B101_deg a (fun k _ ↦ haA k)] at hclU2F
          exact right_ne_zero_of_mul hclU2F
        have hPx_coeff1 : Px.coeff 1 =
            -((eval (a ∘ lowerInitSub 1) G + v 0 * eval (a ∘ lowerInitSub 1) a11) *
              (eval (a ∘ lowerInitSub 1) F + v 1 * eval (a ∘ lowerInitSub 1) b11) *
              v 0 ^ 2 * v 1 * (1 + d0 * v 1) *
              eval (a ∘ lowerInitSub 0) F * eval (upperProf P a 0) G * eval (upperProf P a 2) F *
              eval v Q2) := by
          simp only [Px, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg,
            coeff_one_mul, coeff_zero_mul, Polynomial.coeff_C, Polynomial.coeff_X,
            show (1 : ℕ) ≠ 0 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
            Q2, map_add, map_mul, eval_X, eval_C]
          rw [hFU2]; field_simp [hGL2, hFL0, hU0G]; ring
        rw [hPx_coeff1, Polynomial.coeff_zero] at hc1
        have hfac : -(eval (a ∘ lowerInitSub 0) F * eval (upperProf P a 0) G * eval (upperProf P a 2) F *
            (eval (a ∘ lowerInitSub 1) G + v 0 * eval (a ∘ lowerInitSub 1) a11) *
            (eval (a ∘ lowerInitSub 1) F + v 1 * eval (a ∘ lowerInitSub 1) b11) *
            v 0 ^ 2 * v 1 * (1 + d0 * v 1)) * eval v Q2 = 0 := by linear_combination hc1
        exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hFL0 hU0G) hFU2_ne) hGL1v) hFL1v) (pow_ne_zero 2 hv0))
          hv1) h1d0))
      have h0 := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then y else z)) hQ2_0
      simp only [Q2, map_zero, map_add, map_mul, eval_C, eval_X, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h0; linear_combination h0
    have hbi_c := bilinear_eq_zero_coeffs
      (c00 := 0)
      (c10 := eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) - d3 * eval (a ∘ lowerInitSub 2) F)
      (c01 := eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) - d2 * eval (a ∘ lowerInitSub 2) G)
      (c11 := eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P) - d0 * d3 * eval (a ∘ lowerInitSub 2) F -
        d1 * d2 * eval (a ∘ lowerInitSub 2) G)
      (fun y z ↦ by have h1 := hbi y z; linear_combination h1)
    have h101 : eval (a ∘ lowerInitSub 2) q3 * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) =
        eval (a ∘ lowerInitSub 2) p3 * eval (a ∘ lowerInitSub 2) F := by
      have h1 := hbi_c.2.1; dsimp only [d3] at h1; field_simp [hq3v] at h1; linear_combination h1
    have h110 : eval (a ∘ lowerInitSub 2) q2 * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) =
        eval (a ∘ lowerInitSub 2) p2 * eval (a ∘ lowerInitSub 2) G := by
      have h1 := hbi_c.2.2.1; dsimp only [d2] at h1; field_simp [hq2v] at h1; linear_combination h1
    have h111 : eval (a ∘ lowerInitSub 2) q * eval (a ∘ lowerInitSub 2) q1 *
        eval (a ∘ lowerInitSub 2) q2 * eval (a ∘ lowerInitSub 2) q3 * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P) =
      eval (a ∘ lowerInitSub 2) q1 * eval (a ∘ lowerInitSub 2) q2 *
        eval (a ∘ lowerInitSub 2) p * eval (a ∘ lowerInitSub 2) p3 * eval (a ∘ lowerInitSub 2) F +
      eval (a ∘ lowerInitSub 2) q * eval (a ∘ lowerInitSub 2) q3 *
        eval (a ∘ lowerInitSub 2) p1 * eval (a ∘ lowerInitSub 2) p2 * eval (a ∘ lowerInitSub 2) G := by
      have h1 := hbi_c.2.2.2; dsimp only [d0, d1, d2, d3] at h1
      field_simp [hq0v, hq1v, hq2v, hq3v] at h1; linear_combination h1
    exact ⟨h110, h101, h111⟩
  -- Lift the three `L₂` identities to `MvPolynomial NonTop4 K`:
  have hq2_A110 : q2 * AllZeroHyp.A110 P = p2 * G := by
    have hren : rename (lowerInitSub 2) (q2 * AllZeroHyp.A110 P - p2 * G) = 0 :=
      CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_op2_ne fun a ha ↦ by
        simp only [eval_rename, map_sub, map_mul]; exact sub_eq_zero.mpr (hA1_pt a ha).1
    exact sub_eq_zero.mp (MvPolynomial.rename_injective _ (lowerInitSub_injective 2) (by simpa using hren))
  have hq3_A101 : q3 * AllZeroHyp.A101 P = p3 * F := by
    have hren : rename (lowerInitSub 2) (q3 * AllZeroHyp.A101 P - p3 * F) = 0 :=
      CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_op2_ne fun a ha ↦ by
        simp only [eval_rename, map_sub, map_mul]; exact sub_eq_zero.mpr (hA1_pt a ha).2.1
    exact sub_eq_zero.mp (MvPolynomial.rename_injective _ (lowerInitSub_injective 2) (by simpa using hren))
  have hq_A111 : q * q1 * q2 * q3 * AllZeroHyp.A111 P = q1 * q2 * p * p3 * F + q * q3 * p1 * p2 * G := by
    have hren : rename (lowerInitSub 2) (q * q1 * q2 * q3 * AllZeroHyp.A111 P - (q1 * q2 * p * p3 * F + q * q3 * p1 * p2 * G)) = 0 :=
      CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_op2_ne fun a ha ↦ by
        simp only [eval_rename, map_sub, map_add, map_mul]; exact sub_eq_zero.mpr (hA1_pt a ha).2.2
    exact sub_eq_zero.mp (MvPolynomial.rename_injective _ (lowerInitSub_injective 2) (by simpa using hren))
  exact ⟨p, q, hpd, hqd, hqne, hpS, hqS, hcop, hqb11, hq1_a11, hq2_A110, hq3_A101, hq_A111⟩

/-- Helper: `(mA-e01-4)` expansion in `e01V → 0` for `r ∈ {3, 4}` (§7.1.2)! -/
private theorem step4_mA_e01_4 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hB110 : B110 P = 0) (hA001 : A001 P = 0)
    {p q : MvPolynomial NonTop4 K} (hpS : p.vars ⊆ S3) (hqS : q.vars ⊆ S3)
    (hqb11 : q * AllZeroHyp.B111 P = p * B101 P)
    (hq1_a11 : rename (shiftS3 1) q * AllZeroHyp.A011 P = rename (shiftS3 1) p * A010 P)
    (hq2_A110 : rename (shiftS3 2) q * AllZeroHyp.A110 P = rename (shiftS3 2) p * A010 P)
    (hq3_A101 : rename (shiftS3 3) q * AllZeroHyp.A101 P = rename (shiftS3 3) p * B101 P)
    (hq_A111 : q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q * AllZeroHyp.A111 P =
      rename (shiftS3 1) q * rename (shiftS3 2) q * p * rename (shiftS3 3) p * B101 P +
      q * rename (shiftS3 3) q * rename (shiftS3 1) p * rename (shiftS3 2) p * A010 P)
    (r : Fin 5) (hr : r = 3 ∨ r = 4) (a : InitialData 4 K)
    (hA234 : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval a (lowerA4 (polyFn P) m) ≠ 0)
    (hA0_0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P) ≠ 0)
    (hA0_1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0)
    (hB1_0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.B1 P) ≠ 0)
    (hB1_1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) ≠ 0)
    (hF2 : eval (upperProf P a 2) (B101 P) ≠ 0)
    (hG2 : eval (upperProf P a 2) (A010 P) ≠ 0)
    (hGr : eval (upperProf P a r) (A010 P) ≠ 0)
    (hq_U2 : ∀ k : Fin 4, eval (upperProf P a 2) (rename (shiftS3 k) q) ≠ 0)
    (hq_Ur : ∀ k : Fin 4, eval (upperProf P a r) (rename (shiftS3 k) q) ≠ 0) :
    let F := B101 P; let G := A010 P
    let c0 := eval (a ∘ lowerInitSub 0) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P)
    let c1 := eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P)
    let dU : Fin 5 → Fin 4 → K := fun s k ↦
      eval (upperProf P a s) (rename (shiftS3 k) p) / eval (upperProf P a s) (rename (shiftS3 k) q)
    eval (upperProf P a 2) G * (dU 2 0 - dU r 0) +
      c1 * eval (upperProf P a 2) G * (dU 2 1 - dU r 1) +
      c0 * eval (upperProf P a 2) G * (dU 2 2 - dU r 2) -
      c0 * c1 * eval (upperProf P a 2) F * (dU 2 3 - dU r 3) = 0 := by
  intro F G c0 c1 dU
  have hMA := hb.cand.multiAffine
  let r0 := eval (a ∘ lowerInitSub 0) (AllZeroHyp.A1 P) / eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P)
  let r1 := eval (a ∘ lowerInitSub 1) (AllZeroHyp.A1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P)
  have hc0_ne : c0 ≠ 0 := div_ne_zero hB1_0 hA0_0
  have hc1_ne : c1 ≠ 0 := div_ne_zero hB1_1 hA0_1
  -- Pointwise factorization of `topBSub P` and `topASub P` at any `u` with `q_k(u) ≠ 0`:
  have hAB_fac (u : NonTop4 → K) (huq : ∀ k : Fin 4, eval u (rename (shiftS3 k) q) ≠ 0) :
      let dk : Fin 4 → K := fun k ↦ eval u (rename (shiftS3 k) p) / eval u (rename (shiftS3 k) q)
      eval u (topBSub P) = u (w3Sub 0) * u (w3Sub 1) * (1 + dk 0 * u w23SubB) * eval u F ∧
      eval u (topASub P) = u w23SubB * (1 + dk 1 * u (w3Sub 1)) * (1 + dk 2 * u (w3Sub 0)) * eval u G +
        dk 3 * (u (w3Sub 0) * u (w3Sub 1) * (1 + dk 0 * u w23SubB) * eval u F) := by
    intro dk
    have hq0 : eval u q ≠ 0 := by have h0 := huq 0; rw [rename_shiftS3_zero] at h0; exact h0
    have hq1 := huq 1; have hq2 := huq 2; have hq3 := huq 3
    have hb11_u : eval u (AllZeroHyp.B111 P) = dk 0 * eval u F := by
      have h1 := congrArg (MvPolynomial.eval u) hqb11; simp only [map_mul] at h1
      dsimp only [dk]; rw [rename_shiftS3_zero, rename_shiftS3_zero]; field_simp [hq0]; linear_combination h1
    have ha11_u : eval u (AllZeroHyp.A011 P) = dk 1 * eval u G := by
      have h1 := congrArg (MvPolynomial.eval u) hq1_a11; simp only [map_mul] at h1
      dsimp only [dk]; field_simp [hq1]; linear_combination h1
    have h110_u : eval u (AllZeroHyp.A110 P) = dk 2 * eval u G := by
      have h1 := congrArg (MvPolynomial.eval u) hq2_A110; simp only [map_mul] at h1
      dsimp only [dk]; field_simp [hq2]; linear_combination h1
    have h101_u : eval u (AllZeroHyp.A101 P) = dk 3 * eval u F := by
      have h1 := congrArg (MvPolynomial.eval u) hq3_A101; simp only [map_mul] at h1
      dsimp only [dk]; field_simp [hq3]; linear_combination h1
    have h111_u : eval u (AllZeroHyp.A111 P) = dk 0 * dk 3 * eval u F + dk 1 * dk 2 * eval u G := by
      have h1 := congrArg (MvPolynomial.eval u) hq_A111; simp only [map_add, map_mul] at h1
      dsimp only [dk] at h1 ⊢; rw [rename_shiftS3_zero, rename_shiftS3_zero]
      field_simp [hq0, hq1, hq2, hq3] at h1 ⊢; linear_combination h1
    constructor
    · rw [hb.B_eq, hb.B1_decomp, hB110]; simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, hb11_u]; ring
    · rw [hb.A_eq, hb.A0_decomp, hb.A1_decomp, hA001]
      simp only [map_add, map_mul, map_zero, eval_X, mul_zero, add_zero, ha11_u, h110_u, h101_u, h111_u]; ring
  -- Varying `t := a e01V` freezes all `S₁₂`-coordinates of `U₂` and `U_r` (`r ∈ {3, 4}`):
  have hU_S12_e01 (s : Fin 5) (hs : s = 2 ∨ s = 3 ∨ s = 4) (t : K)
      {Q : MvPolynomial NonTop4 K} (hQS : Q.vars ⊆ S12) :
      eval (upperProf P (update a e01V t) s) Q = eval (upperProf P a s) Q := by
    refine eval_congr_vars fun v hv ↦ ?_
    have hvS := hQS hv
    have hne : v ≠ w3Sub 0 ∧ v ≠ w3Sub 1 ∧ v ≠ w23SubB := by
      simp only [S12, Finset.mem_erase] at hvS; exact ⟨hvS.2.2.1, hvS.2.1, hvS.1⟩
    refine upperProf_update_of_avoid hMA (fun hw h' ↦ ?_) (fun hw ↦ ?_) a t
    · have hs' : Fin.insertNth (α := fun _ ↦ Bool) s true v.1 = Fin.insertNth (α := fun _ ↦ Bool) s true w23SubB.1 := by
        have hval := congrArg Subtype.val h'
        rcases hs with rfl | rfl | rfl <;> exact hval.trans (by decide)
      exact hne.2.2 (Subtype.ext (insertNth_bool_injective s true hs'))
    · obtain ⟨heq_up, hms⟩ := eq_upSlot_of_not_lt s v hw
      have hne01 : missCoord (Fin.insertNth s true v.1) ≠ 0 ∧ missCoord (Fin.insertNth s true v.1) ≠ 1 := by
        rcases hs with rfl | rfl | rfl <;>
          exact ⟨fun h0 ↦ hne.1 (heq_up.trans (by rw [h0]; decide)),
                 fun h1 ↦ hne.2.1 (heq_up.trans (by rw [h1]; decide))⟩
      generalize missCoord (Fin.insertNth s true v.1) = k at hne01 ⊢
      rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) k with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne01.1
      · exact absurd rfl hne01.2
      · decide
      · decide
      · decide
  -- Define the degree-`≤ 3` polynomial `Pt(X)` = `(1 + r0 X)(1 + r1 X) * [(B(U₂)/(Z₀ Z₁))*(A(U_r)/X) - (2 ↔ r)]`:
  let D0p : Polynomial K := 1 + Polynomial.C r0 * Polynomial.X
  let D1p : Polynomial K := 1 + Polynomial.C r1 * Polynomial.X
  let Z0n : Polynomial K := Polynomial.C (-c0) * Polynomial.X
  let Z1n : Polynomial K := Polynomial.C (-c1) * Polynomial.X
  let B2p : Polynomial K := (1 + Polynomial.C (dU 2 0) * Polynomial.X) * Polynomial.C (eval (upperProf P a 2) F)
  let Brp : Polynomial K := (1 + Polynomial.C (dU r 0) * Polynomial.X) * Polynomial.C (eval (upperProf P a r) F)
  let A2p : Polynomial K := (D1p + Polynomial.C (dU 2 1) * Z1n) * (D0p + Polynomial.C (dU 2 2) * Z0n) *
      Polynomial.C (eval (upperProf P a 2) G) +
    Polynomial.C (c0 * c1 * dU 2 3) * Polynomial.X * B2p
  let Arp : Polynomial K := (D1p + Polynomial.C (dU r 1) * Z1n) * (D0p + Polynomial.C (dU r 2) * Z0n) *
      Polynomial.C (eval (upperProf P a r) G) +
    Polynomial.C (c0 * c1 * dU r 3) * Polynomial.X * Brp
  let Pt : Polynomial K := B2p * Arp - Brp * A2p
  have hPt_zero : Pt = 0 := by
    let qt : Polynomial K := Polynomial.X * D0p * D1p
    have hqt : qt ≠ 0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero
      (fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [D0p] using congrArg (fun p : Polynomial K ↦ p.eval 0) h0)))
      (fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [D1p] using congrArg (fun p : Polynomial K ↦ p.eval 0) h0))
    refine poly_eq_zero_of_eval_zero_outside Pt qt hqt fun t ht ↦ ?_
    simp only [qt, D0p, D1p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, mul_ne_zero_iff] at ht
    obtain ⟨⟨ht0, hd0⟩, hd1⟩ := ht
    let at_ := update a e01V t
    have hA0_t : eval at_ (lowerA4 (polyFn P) 0) = eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P) * (1 + r0 * t) := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 0 e01V (w3Sub 0) (by decide) a t,
        hb.A_eq, map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem (notMem_vars_evalZeroVar _ _),
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))]
      dsimp only [r0]; field_simp [hA0_0]
    have hA1_t : eval at_ (lowerA4 (polyFn P) 1) = eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * (1 + r1 * t) := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 1 e01V (w3Sub 0) (by decide) a t,
        hb.A_eq, map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem (notMem_vars_evalZeroVar _ _),
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))]
      dsimp only [r1]; field_simp [hA0_1]
    have hB0_t : eval (at_ ∘ lowerInitSub 0) (topBSub P) = t * eval (a ∘ lowerInitSub 0) (AllZeroHyp.B1 P) := by
      rw [comp_update_lowerInitSub_eq 0 e01V (w3Sub 0) (by decide) a t, hb.B_eq, map_mul, eval_X, update_self,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0)))]
    have hB1_t : eval (at_ ∘ lowerInitSub 1) (topBSub P) = t * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) := by
      rw [comp_update_lowerInitSub_eq 1 e01V (w3Sub 0) (by decide) a t, hb.B_eq, map_mul, eval_X, update_self,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0)))]
    have hat_A : ∀ m : Fin 5, eval at_ (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
      · rw [hA0_t]; exact mul_ne_zero hA0_0 hd0
      · rw [hA1_t]; exact mul_ne_zero hA0_1 hd1
      · dsimp only [at_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 2 (by decide : e01V.1 2 = true),
          ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact hA234 2 (by decide) (by decide)
      · dsimp only [at_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 3 (by decide : e01V.1 3 = true),
          ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact hA234 3 (by decide) (by decide)
      · dsimp only [at_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e01V.1 4 = true),
          ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact hA234 4 (by decide) (by decide)
    have hZ0_t : lowerZ P id at_ 0 = -c0 * t / (1 + r0 * t) := by
      rw [lowerZ_id_eq hMA, hB0_t, ← eval_rename (k := lowerInitSub 0) (g := at_), ← lowerA4_eq_rename_topASub hMA, hA0_t]
      dsimp only [c0]; field_simp [hA0_0, hd0]
    have hZ1_t : lowerZ P id at_ 1 = -c1 * t / (1 + r1 * t) := by
      rw [lowerZ_id_eq hMA, hB1_t, ← eval_rename (k := lowerInitSub 1) (g := at_), ← lowerA4_eq_rename_topASub hMA, hA1_t]
      dsimp only [c1]; field_simp [hA0_1, hd1]
    have hshS12 (k : Fin 4) {Q : MvPolynomial NonTop4 K} (hQS : Q.vars ⊆ S3) : (rename (shiftS3 k) Q).vars ⊆ S12 := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename (shiftS3 k) Q hv)
      have hw3 := hQS hw; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hw3
      fin_cases k <;> rcases hw3 with rfl | rfl | rfl <;> decide
    have hcr := cross_upperProf hb.cand at_ 2 r hat_A
    have hfac2 := hAB_fac (upperProf P at_ 2) (fun k ↦ by rw [hU_S12_e01 2 (Or.inl rfl) t (hshS12 k hqS)]; exact hq_U2 k)
    have hfacr := hAB_fac (upperProf P at_ r) (fun k ↦ by rw [hU_S12_e01 r (Or.inr hr) t (hshS12 k hqS)]; exact hq_Ur k)
    dsimp only at hfac2 hfacr
    have hU2_coords : upperProf P at_ 2 (w3Sub 0) = -c0 * t / (1 + r0 * t) ∧
        upperProf P at_ 2 (w3Sub 1) = -c1 * t / (1 + r1 * t) ∧ upperProf P at_ 2 w23SubB = t :=
      ⟨by rw [show w3Sub 0 = upSlot 2 0 from by decide, upperProf_upSlot P at_ (by decide), hZ0_t],
       by rw [show w3Sub 1 = upSlot 2 1 from by decide, upperProf_upSlot P at_ (by decide), hZ1_t],
       by rw [upperProf_eq_of_lt_eq P at_ 2 w23SubB e01V (by decide) (by decide)]; dsimp only [at_]; simp⟩
    have hUr_coords : upperProf P at_ r (w3Sub 0) = -c0 * t / (1 + r0 * t) ∧
        upperProf P at_ r (w3Sub 1) = -c1 * t / (1 + r1 * t) ∧ upperProf P at_ r w23SubB = t := by
      rcases hr with rfl | rfl
      · exact ⟨by rw [show w3Sub 0 = upSlot 3 0 from by decide, upperProf_upSlot P at_ (by decide), hZ0_t],
         by rw [show w3Sub 1 = upSlot 3 1 from by decide, upperProf_upSlot P at_ (by decide), hZ1_t],
         by rw [upperProf_eq_of_lt_eq P at_ 3 w23SubB e01V (by decide) (by decide)]; dsimp only [at_]; simp⟩
      · exact ⟨by rw [show w3Sub 0 = upSlot 4 0 from by decide, upperProf_upSlot P at_ (by decide), hZ0_t],
         by rw [show w3Sub 1 = upSlot 4 1 from by decide, upperProf_upSlot P at_ (by decide), hZ1_t],
         by rw [upperProf_eq_of_lt_eq P at_ 4 w23SubB e01V (by decide) (by decide)]; dsimp only [at_]; simp⟩
    have hd_eq (s : Fin 5) (hs : s = 2 ∨ s = 3 ∨ s = 4) (k : Fin 4) :
        eval (upperProf P at_ s) (rename (shiftS3 k) p) / eval (upperProf P at_ s) (rename (shiftS3 k) q) = dU s k := by
      dsimp only [dU]
      rw [hU_S12_e01 s hs t (hshS12 k hpS), hU_S12_e01 s hs t (hshS12 k hqS)]
    rw [hfac2.1, hfac2.2, hfacr.1, hfacr.2,
      hU2_coords.1, hU2_coords.2.1, hU2_coords.2.2, hUr_coords.1, hUr_coords.2.1, hUr_coords.2.2,
      hU_S12_e01 2 (Or.inl rfl) t (vars_subset_S12_of_dead hb.B101_dead),
      hU_S12_e01 2 (Or.inl rfl) t (vars_subset_S12_of_dead hb.A010_dead),
      hU_S12_e01 r (Or.inr hr) t (vars_subset_S12_of_dead hb.B101_dead),
      hU_S12_e01 r (Or.inr hr) t (vars_subset_S12_of_dead hb.A010_dead),
      hd_eq 2 (Or.inl rfl) 0, hd_eq 2 (Or.inl rfl) 1, hd_eq 2 (Or.inl rfl) 2, hd_eq 2 (Or.inl rfl) 3,
      hd_eq r (Or.inr hr) 0, hd_eq r (Or.inr hr) 1, hd_eq r (Or.inr hr) 2, hd_eq r (Or.inr hr) 3] at hcr
    have hmul : (c0 * c1 * t ^ 3) * Pt.eval t = 0 := by
      simp only [Pt, B2p, Brp, A2p, Arp, D0p, D1p, Z0n, Z1n, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [F, G] at hcr ⊢
      exact field_clear_mA_e01 t c0 c1 r0 r1 _ _ _ _ (dU 2 0) (dU 2 1) (dU 2 2) (dU 2 3)
        (dU r 0) (dU r 1) (dU r 2) (dU r 3) hd0 hd1 hcr
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero hc0_ne hc1_ne) (pow_ne_zero 3 ht0))
  -- Read `Pt.coeff 0` (`F(U₂) G(U_r) = F(U_r) G(U₂)`) and `Pt.coeff 1` (`(mA-e01-4)`)!
  have hc0_eq : eval (upperProf P a 2) F * eval (upperProf P a r) G =
      eval (upperProf P a r) F * eval (upperProf P a 2) G := by
    have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hPt_zero
    simp only [Pt, B2p, Brp, A2p, Arp, D0p, D1p, Z0n, Z1n, Polynomial.eval_zero, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, zero_mul, add_zero, one_mul, mul_one] at h0
    exact sub_eq_zero.mp h0
  have hPt_c1 : Pt.coeff 1 =
      eval (upperProf P a 2) F * eval (upperProf P a r) G * (dU 2 0 - c1 * dU r 1 - c0 * dU r 2 + r0 + r1) -
      eval (upperProf P a r) F * eval (upperProf P a 2) G * (dU r 0 - c1 * dU 2 1 - c0 * dU 2 2 + r0 + r1) +
      c0 * c1 * eval (upperProf P a 2) F * eval (upperProf P a r) F * (dU r 3 - dU 2 3) := by
    simp only [Pt, B2p, Brp, A2p, Arp, D0p, D1p, Z0n, Z1n, Polynomial.coeff_sub, Polynomial.coeff_add,
      coeff_one_mul, coeff_zero_mul, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one,
      show (1 : ℕ) ≠ 0 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
    ring
  have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hPt_zero
  rw [hPt_c1, Polynomial.coeff_zero] at hc1
  have hfac : eval (upperProf P a 2) F * eval (upperProf P a r) G *
      (eval (upperProf P a 2) G * (dU 2 0 - dU r 0) +
        c1 * eval (upperProf P a 2) G * (dU 2 1 - dU r 1) +
        c0 * eval (upperProf P a 2) G * (dU 2 2 - dU r 2) -
        c0 * c1 * eval (upperProf P a 2) F * (dU 2 3 - dU r 3)) = 0 := by
    linear_combination eval (upperProf P a 2) G * hc1 -
      (eval (upperProf P a 2) G * (dU r 0 - c1 * dU 2 1 - c0 * dU 2 2 + r0 + r1) -
       c0 * c1 * eval (upperProf P a 2) F * (dU r 3 - dU 2 3)) * hc0_eq
  exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hF2 hGr)

/-- Direct upper-face coordinate map `directInit r v`: sends `v` to `Fin.insertNth r true v.1`
when its weight is `< 4` (and `w0V` as a dummy otherwise). -/
private def directInit (r : Fin 5) (v : NonTop4) : InitialVertex 4 :=
  if h : Cube.weight (Fin.insertNth r true v.1) < 4 then ⟨Fin.insertNth r true v.1, h⟩ else w0V

private theorem eval_upperProf_eq_rename_directInit {P : MvPolynomial (Vertex 4) K} (r : Fin 5)
    (a : InitialData 4 K) {Q : MvPolynomial NonTop4 K}
    (hQ : ∀ v ∈ Q.vars, Cube.weight (Fin.insertNth r true v.1) < 4) :
    eval (upperProf P a r) Q = eval a (rename (directInit r) Q) := by
  rw [eval_rename]
  refine eval_congr_vars fun v hv ↦ ?_
  have hlt := hQ v hv
  simp only [Function.comp, directInit, hlt, ↓reduceDIte]
  exact upperProf_of_lt P a r v hlt

private theorem rename_directInit_ne_zero (r : Fin 5) {Q : MvPolynomial NonTop4 K}
    (hQ : ∀ v ∈ Q.vars, Cube.weight (Fin.insertNth r true v.1) < 4) (hQne : Q ≠ 0) :
    rename (directInit r) Q ≠ 0 := by
  intro h0
  let g : InitialVertex 4 → NonTop4 := fun w ↦
    if hw : ∃ v ∈ Q.vars, directInit r v = w then Classical.choose hw else bSubB
  have hg_left : ∀ v ∈ Q.vars, g (directInit r v) = v := fun v hv ↦ by
    have hex : ∃ u ∈ Q.vars, directInit r u = directInit r v := ⟨v, hv, rfl⟩
    dsimp only [g]; simp only [hex, ↓reduceDIte]
    have hsp := Classical.choose_spec hex
    generalize hu : Classical.choose hex = u at hsp ⊢
    have hlt1 := hQ u hsp.1; have hlt2 := hQ v hv
    have heq := hsp.2; simp only [directInit, hlt1, hlt2, ↓reduceDIte, Subtype.mk.injEq] at heq
    exact Subtype.ext (insertNth_bool_injective r true heq)
  have hback : rename g (rename (directInit r) Q) = Q := by
    rw [rename_rename, rename_eq]
    conv_rhs => rw [← aeval_X_left_apply (R := K) Q]
    exact aeval_congr_vars fun v hv ↦ by simp [Function.comp, hg_left v hv]
  rw [h0, map_zero] at hback; exact hQne hback.symm

private theorem directInit_bit_true (r : Fin 5) {v : NonTop4}
    (hlt : Cube.weight (Fin.insertNth r true v.1) < 4) : (directInit r v).1 r = true := by
  simp only [directInit, hlt, ↓reduceDIte, Fin.insertNth_apply_same (α := fun _ ↦ Bool)]

private theorem notMem_vars_rename_directInit_of_bit_false (r : Fin 5) {Q : MvPolynomial NonTop4 K}
    (hQ : ∀ v ∈ Q.vars, Cube.weight (Fin.insertNth r true v.1) < 4)
    {w : InitialVertex 4} (hw : w.1 r = false) :
    w ∉ (rename (directInit r) Q).vars := fun hm ↦ by
  obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp (vars_rename (directInit r) Q hm)
  have h1 := directInit_bit_true r (hQ v hv)
  rw [hvw, hw] at h1; cases h1

private theorem pderiv_rename_directInit (r : Fin 5) {Q : MvPolynomial NonTop4 K}
    (hQ : ∀ v ∈ Q.vars, Cube.weight (Fin.insertNth r true v.1) < 4)
    {u : NonTop4} (hu : Cube.weight (Fin.insertNth r true u.1) < 4) :
    pderiv (directInit r u) (rename (directInit r) Q) = rename (directInit r) (pderiv u Q) := by
  rw [Q.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [monomial_eq, map_mul, rename_C, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero, Finsupp.prod]
  congr 1
  have hsub : ∀ v ∈ m.support, Cube.weight (Fin.insertNth r true v.1) < 4 := fun v hv ↦
    hQ v ((mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)
  by_cases hum : u ∈ m.support
  · rw [← Finset.mul_prod_erase m.support _ hum, map_mul, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    have hrest_not_u : u ∉ (∏ v ∈ m.support.erase u, (X v : MvPolynomial NonTop4 K) ^ m v).vars := fun hmem ↦ by
      obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
      have hv' : u = v := Finset.mem_singleton.mp (by rw [← vars_X (R := K)]; exact vars_pow _ _ hvu)
      exact (Finset.mem_erase.mp hv).1 hv'.symm
    have hrest_not_du : directInit r u ∉ (rename (directInit r) (∏ v ∈ m.support.erase u, (X v : MvPolynomial NonTop4 K) ^ m v)).vars := fun hmem ↦ by
      obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp (vars_rename (directInit r) _ hmem)
      obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (vars_prod _ hv)
      have hvw' : v = w := Finset.mem_singleton.mp (by rw [← vars_X (R := K)]; exact vars_pow _ _ hvw)
      subst hvw'
      have hltw := hsub v (Finset.mem_erase.mp hw).2
      simp only [directInit, hltw, hu, ↓reduceDIte, Subtype.mk.injEq] at hvu
      exact (Finset.mem_erase.mp hw).1 (Subtype.ext (insertNth_bool_injective r true hvu))
    rw [pderiv_eq_zero_of_notMem_vars hrest_not_u, pderiv_eq_zero_of_notMem_vars hrest_not_du]
    simp only [map_zero, mul_zero, zero_add, map_pow, rename_X]
    congr 1
    induction (m u) with
    | zero => simp only [pow_zero, map_one, Derivation.map_one_eq_zero, map_zero]
    | succ n ih =>
      rw [pow_succ, pow_succ, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, map_pow, map_one, rename_X, pderiv_X_self, ih]
  · have hnot_u : u ∉ (∏ v ∈ m.support, (X v : MvPolynomial NonTop4 K) ^ m v).vars := fun hmem ↦ by
      obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
      have hv' : u = v := Finset.mem_singleton.mp (by rw [← vars_X (R := K)]; exact vars_pow _ _ hvu)
      exact hum (hv' ▸ hv)
    have hnot_du : directInit r u ∉ (rename (directInit r) (∏ v ∈ m.support, (X v : MvPolynomial NonTop4 K) ^ m v)).vars := fun hmem ↦ by
      obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp (vars_rename (directInit r) _ hmem)
      obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (vars_prod _ hv)
      have hvw' : v = w := Finset.mem_singleton.mp (by rw [← vars_X (R := K)]; exact vars_pow _ _ hvw)
      subst hvw'
      simp only [directInit, hsub v hw, hu, ↓reduceDIte, Subtype.mk.injEq] at hvu
      exact hum (Subtype.ext (insertNth_bool_injective r true hvu) ▸ hw)
    rw [pderiv_eq_zero_of_notMem_vars hnot_u, pderiv_eq_zero_of_notMem_vars hnot_du, map_zero]

/-- Helper: `S3` variables and `shiftS3 1 S3` variables all have weight `< 4` under `Fin.insertNth r true`
for `r ∈ {2, 3, 4}` (and `shiftS3 2 S3` for `r ∈ {2, 3, 4}` as well). -/
private theorem directInit_lt_S3 {Q : MvPolynomial NonTop4 K} (hQS : Q.vars ⊆ S3) (r : Fin 5) (hr : r = 2 ∨ r = 3 ∨ r = 4) :
    ∀ v ∈ Q.vars, Cube.weight (Fin.insertNth r true v.1) < 4 := fun v hv ↦ by
  have hv3 := hQS hv; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hv3
  rcases hr with rfl | rfl | rfl <;> rcases hv3 with rfl | rfl | rfl <;> decide

private theorem directInit_lt_shift1 {Q : MvPolynomial NonTop4 K} (hQS : Q.vars ⊆ S3) (r : Fin 5) (hr : r = 2 ∨ r = 3 ∨ r = 4) :
    ∀ v ∈ (rename (shiftS3 1) Q).vars, Cube.weight (Fin.insertNth r true v.1) < 4 := fun v hv ↦ by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename (shiftS3 1) Q hv)
  have hw3 := hQS hw; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hw3
  rcases hr with rfl | rfl | rfl <;> rcases hw3 with rfl | rfl | rfl <;> decide

private theorem directInit_lt_shift2 {Q : MvPolynomial NonTop4 K} (hQS : Q.vars ⊆ S3) (r : Fin 5) (hr : r = 2 ∨ r = 3 ∨ r = 4) :
    ∀ v ∈ (rename (shiftS3 2) Q).vars, Cube.weight (Fin.insertNth r true v.1) < 4 := fun v hv ↦ by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename (shiftS3 2) Q hv)
  have hw3 := hQS hw; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hw3
  rcases hr with rfl | rfl | rfl <;> rcases hw3 with rfl | rfl | rfl <;> decide

/-- Helper: `step4_mA` `U₂` independence under `(e02V, e12V)` on `S12`, `U₃` independence on
`S12 \ {w03, w13, y2}`, and `L₀, L₁, L₂` independence on `S12`. -/
private theorem step4_xy_indep [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (a : InitialData 4 K) (x y : K) :
    (∀ {Q : MvPolynomial NonTop4 K}, Q.vars ⊆ S12 →
      eval (upperProf P (update (update a e02V x) e12V y) 2) Q = eval (upperProf P a 2) Q) ∧
    (∀ {Q : MvPolynomial NonTop4 K}, Q.vars ⊆ S12 → w03SubB ∉ Q.vars → w13SubB ∉ Q.vars → w3Sub 2 ∉ Q.vars →
      eval (upperProf P (update (update a e02V x) e12V y) 3) Q = eval (upperProf P a 3) Q) ∧
    (∀ (m : Fin 5), m = 0 ∨ m = 1 ∨ m = 2 → ∀ {Q : MvPolynomial NonTop4 K}, Q.vars ⊆ S12 →
      eval (update (update a e02V x) e12V y ∘ lowerInitSub m) Q = eval (a ∘ lowerInitSub m) Q) := by
  refine ⟨fun {Q} hQS ↦ ?_, fun {Q} hQS hno1 hno2 hno3 ↦ ?_, fun m hm {Q} hQS ↦ ?_⟩
  · have hstep (e : InitialVertex 4) (he : e = e02V ∨ e = e12V) (b : InitialData 4 K) (t : K) :
        eval (upperProf P (update b e t) 2) Q = eval (upperProf P b 2) Q := by
      refine eval_congr_vars fun v hv ↦ ?_
      have hvS := hQS hv
      have hne : v ≠ w3Sub 0 ∧ v ≠ w3Sub 1 := by
        simp only [S12, Finset.mem_erase] at hvS; exact ⟨hvS.2.2.1, hvS.2.1⟩
      refine upperProf_update_of_avoid hMA (fun hw h' ↦ ?_) (fun hw ↦ ?_) b t
      · have hb2 := congrArg (fun w : InitialVertex 4 ↦ w.1 2) h'
        simp only [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb2
        rcases he with rfl | rfl <;> exact absurd hb2 (by decide)
      · obtain ⟨heq_up, hm2⟩ := eq_upSlot_of_not_lt 2 v hw
        have hne01 : missCoord (Fin.insertNth 2 true v.1) ≠ 0 ∧ missCoord (Fin.insertNth 2 true v.1) ≠ 1 :=
          ⟨fun h0 ↦ hne.1 (heq_up.trans (by rw [h0]; decide)),
           fun h1 ↦ hne.2 (heq_up.trans (by rw [h1]; decide))⟩
        generalize missCoord (Fin.insertNth 2 true v.1) = k at hm2 hne01 ⊢
        rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) k with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hne01.1
        · exact absurd rfl hne01.2
        · exact absurd rfl hm2
        · rcases he with rfl | rfl <;> decide
        · rcases he with rfl | rfl <;> decide
    rw [hstep e12V (Or.inr rfl), hstep e02V (Or.inl rfl)]
  · have hstep (e : InitialVertex 4) (he : e = e02V ∨ e = e12V) (b : InitialData 4 K) (t : K) :
        eval (upperProf P (update b e t) 3) Q = eval (upperProf P b 3) Q := by
      refine eval_congr_vars fun v hv ↦ ?_
      have hvS := hQS hv
      have hne : v ≠ w3Sub 0 ∧ v ≠ w3Sub 1 ∧ v ≠ w3Sub 2 ∧ v ≠ w03SubB ∧ v ≠ w13SubB := by
        simp only [S12, Finset.mem_erase] at hvS
        exact ⟨hvS.2.2.1, hvS.2.1, fun h ↦ hno3 (h ▸ hv), fun h ↦ hno1 (h ▸ hv), fun h ↦ hno2 (h ▸ hv)⟩
      refine upperProf_update_of_avoid hMA (fun hw h' ↦ ?_) (fun hw ↦ ?_) b t
      · rcases he with rfl | rfl
        · have hval : Fin.insertNth (α := fun _ ↦ Bool) 3 true v.1 = Fin.insertNth 3 true w13SubB.1 :=
            (congrArg Subtype.val h').trans (by decide)
          exact hne.2.2.2.2 (Subtype.ext (insertNth_bool_injective 3 true hval))
        · have hval : Fin.insertNth (α := fun _ ↦ Bool) 3 true v.1 = Fin.insertNth 3 true w03SubB.1 :=
            (congrArg Subtype.val h').trans (by decide)
          exact hne.2.2.2.1 (Subtype.ext (insertNth_bool_injective 3 true hval))
      · obtain ⟨heq_up, hm3⟩ := eq_upSlot_of_not_lt 3 v hw
        have h4 : missCoord (Fin.insertNth 3 true v.1) = 4 := by
          have hne0 : missCoord (Fin.insertNth 3 true v.1) ≠ 0 := fun h0 ↦ hne.1 (heq_up.trans (by rw [h0]; decide))
          have hne1 : missCoord (Fin.insertNth 3 true v.1) ≠ 1 := fun h1 ↦ hne.2.1 (heq_up.trans (by rw [h1]; decide))
          have hne2 : missCoord (Fin.insertNth 3 true v.1) ≠ 2 := fun h2 ↦ hne.2.2.1 (heq_up.trans (by rw [h2]; decide))
          generalize missCoord (Fin.insertNth 3 true v.1) = k at hm3 hne0 hne1 hne2 ⊢
          rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) k with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hne0
          · exact absurd rfl hne1
          · exact absurd rfl hne2
          · exact absurd rfl hm3
          · rfl
        rw [h4]; rcases he with rfl | rfl <;> decide
    rw [hstep e12V (Or.inr rfl), hstep e02V (Or.inl rfl)]
  · refine eval_congr_vars fun v hv ↦ ?_
    have hvS := hQS hv; simp only [S12, Finset.mem_erase] at hvS
    dsimp only [Function.comp]
    have hne_e12 : lowerInitSub m v ≠ e12V := fun h ↦ by
      rcases hm with rfl | rfl | rfl
      · have hb0 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) h
        simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb0
        have he0 : e12V.1 0 = true := by decide
        rw [he0] at hb0; cases hb0
      · exact hvS.2.1 (lowerInitSub_injective 1 (h.trans (by decide)))
      · exact hvS.2.1 (lowerInitSub_injective 2 (h.trans (by decide)))
    have hne_e02 : lowerInitSub m v ≠ e02V := fun h ↦ by
      rcases hm with rfl | rfl | rfl
      · exact hvS.2.1 (lowerInitSub_injective 0 (h.trans (by decide)))
      · have hb1 := congrArg (fun w : InitialVertex 4 ↦ w.1 1) h
        simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at hb1
        have he1 : e02V.1 1 = true := by decide
        rw [he1] at hb1; cases hb1
      · exact hvS.2.2.1 (lowerInitSub_injective 2 (h.trans (by decide)))
    rw [update_of_ne hne_e12, update_of_ne hne_e02]

/-- Helper: 2-variable specialization homomorphism `(e02V ↦ X 0, e12V ↦ X 1, others ↦ C (a v))`. -/
private def emb2XY (a : InitialData 4 K) : MvPolynomial (InitialVertex 4) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval fun v ↦
    if v = e02V then MvPolynomial.X 0 else if v = e12V then MvPolynomial.X 1 else MvPolynomial.C (a v)

private theorem eval_emb2XY (a : InitialData 4 K) (f : Fin 2 → K) (Q : MvPolynomial (InitialVertex 4) K) :
    eval f (emb2XY a Q) = eval (update (update a e02V (f 0)) e12V (f 1)) Q := by
  dsimp only [emb2XY]; rw [aeval_def, eval_eval₂]
  change eval₂ _ _ _ = eval₂ (RingHom.id K) _ _
  refine eval₂_congr_vars (by ext; simp) fun v _ ↦ ?_
  by_cases h1 : v = e02V
  · subst h1; simp [update_of_ne (by decide : e02V ≠ e12V)]
  · by_cases h2 : v = e12V
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem emb2XY_ne_zero (a : InitialData 4 K) {Q : MvPolynomial (InitialVertex 4) K}
    (haQ : eval a Q ≠ 0) : emb2XY a Q ≠ 0 := fun h0 ↦ haQ (by
  have h1 := congrArg (MvPolynomial.eval ![a e02V, a e12V]) h0
  rw [map_zero, eval_emb2XY] at h1
  have heq : update (update a e02V (a e02V)) e12V (a e12V) = a := by simp
  simpa [heq] using h1)

private theorem shiftS3_vars_subset_S12 (k : Fin 4) {Q : MvPolynomial NonTop4 K} (hQS : Q.vars ⊆ S3) :
    (rename (shiftS3 k) Q).vars ⊆ S12 := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename (shiftS3 k) Q hv)
  have hw3 := hQS hw; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hw3
  fin_cases k <;> rcases hw3 with rfl | rfl | rfl <;> decide

private theorem S2_subset_of_not_u3 {R : MvPolynomial NonTop4 K} (hRS : R.vars ⊆ S3) (hno3 : w1Sub 3 ∉ R.vars) :
    R.vars ⊆ ({bSubB, w1Sub 2} : Finset NonTop4) := fun v hv ↦ by
  have h1 := hRS hv; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
  rcases h1 with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hv hno3

private theorem S2_subset_S3 {R : MvPolynomial NonTop4 K} (h : R.vars ⊆ ({bSubB, w1Sub 2} : Finset NonTop4)) :
    R.vars ⊆ S3 := fun v hv ↦ by
  have h1 := h hv; simp only [Finset.mem_insert, Finset.mem_singleton, S3] at h1 ⊢
  rcases h1 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

private theorem shiftS3_S2_no_u3_targets (k : Fin 4) {R : MvPolynomial NonTop4 K}
    (hRS : R.vars ⊆ ({bSubB, w1Sub 2} : Finset NonTop4)) :
    w03SubB ∉ (rename (shiftS3 k) R).vars ∧ w13SubB ∉ (rename (shiftS3 k) R).vars ∧ w3Sub 2 ∉ (rename (shiftS3 k) R).vars := by
  have hnot (u : NonTop4) (hu : ∀ w ∈ ({bSubB, w1Sub 2} : Finset NonTop4), shiftS3 k w ≠ u) :
      u ∉ (rename (shiftS3 k) R).vars := fun hm ↦ by
    obtain ⟨w, hw, hwu⟩ := Finset.mem_image.mp (vars_rename (shiftS3 k) R hm)
    exact hu w (hRS hw) hwu
  refine ⟨hnot w03SubB (fun w hw ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hw; fin_cases k <;> rcases hw with rfl | rfl <;> decide),
    hnot w13SubB (fun w hw ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hw; fin_cases k <;> rcases hw with rfl | rfl <;> decide),
    hnot (w3Sub 2) (fun w hw ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hw; fin_cases k <;> rcases hw with rfl | rfl <;> decide)⟩

private theorem step4_mA_FB_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) (hFne : B101 P ≠ 0)
    (m : Fin 5) (hm : m = 0 ∨ m = 1 ∨ m = 2) :
    rename (lowerInitSub m) (B101 P) + X w0V * rename (lowerInitSub m) (AllZeroHyp.B111 P) ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (evalZeroVar w0V) h0
  have hw_not : w0V ∉ (rename (lowerInitSub m) (B101 P)).vars := fun hm' ↦ by
    obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) (B101 P) hm')
    have hw0_eq : w0V = lowerInitSub m w23SubB := by rcases hm with rfl | rfl | rfl <;> decide
    exact hb.B101_dead.2.2 ((lowerInitSub_injective m (huw.trans hw0_eq)) ▸ hu)
  rw [map_zero, map_add, map_mul, evalZeroVar_X_self, zero_mul, add_zero, evalZeroVar_eq_self_of_notMem hw_not] at h1
  exact rename_lowerInitSub_ne_zero m hFne h1

private theorem step4_mA_eval_A2_0y [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hA001 : A001 P = 0) (a : InitialData 4 K) (y : K) :
    eval ![0, y] (emb2XY a (lowerA4 (polyFn P) 2)) =
      a w0V * eval (a ∘ lowerInitSub 2) (A010 P) + a w0V * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P) := by
  have hMA := hb.cand.multiAffine
  rw [eval_emb2XY, lowerA4_eq_rename_topASub hMA, eval_rename, hb.A_eq, hb.A0_decomp, hA001]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_add, map_mul, map_zero, eval_X,
    mul_zero, zero_mul, add_zero, Function.comp, show lowerInitSub 2 (w3Sub 0) = e02V from by decide,
    show lowerInitSub 2 w23SubB = w0V from by decide, show lowerInitSub 2 (w3Sub 1) = e12V from by decide,
    update_of_ne (by decide : e02V ≠ e12V), update_self,
    update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
  have hind0 := step4_xy_indep hMA a 0 y
  rw [hind0.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead hb.A010_dead),
    hind0.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead hb.A011_dead)]

private theorem step4_mA_eval_A2_00 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hA001 : A001 P = 0) (a : InitialData 4 K) :
    eval (fun _ ↦ 0) (emb2XY a (lowerA4 (polyFn P) 2)) = a w0V * eval (a ∘ lowerInitSub 2) (A010 P) := by
  have hfun : (fun _ : Fin 2 ↦ (0 : K)) = ![0, (0 : K)] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hfun, step4_mA_eval_A2_0y hb hA001 a 0, mul_zero, zero_mul, add_zero]

private theorem step4_mA_xy_evals [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hB110 : B110 P = 0) (hA001 : A001 P = 0) (a : InitialData 4 K) (x y : K)
    (haA3 : eval a (lowerA4 (polyFn P) 3) ≠ 0) (haA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0)
    (hA0xy : eval (update (update a e02V x) e12V y) (lowerA4 (polyFn P) 0) ≠ 0)
    (hA1xy : eval (update (update a e02V x) e12V y) (lowerA4 (polyFn P) 1) ≠ 0)
    (hA2xy : eval (update (update a e02V x) e12V y) (lowerA4 (polyFn P) 2) ≠ 0)
    (hclG3xy : eval (update (update a e02V x) e12V y) (clearedUpperEval P 3 (A010 P)) ≠ 0) :
    let axy := update (update a e02V x) e12V y
    eval (axy ∘ lowerInitSub 0) (AllZeroHyp.A0 P) =
      a w0V * eval (a ∘ lowerInitSub 0) (A010 P) + a w0V * x * eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P) ∧
    eval (axy ∘ lowerInitSub 0) (AllZeroHyp.B1 P) =
      x * (eval (a ∘ lowerInitSub 0) (B101 P) + a w0V * eval (a ∘ lowerInitSub 0) (AllZeroHyp.B111 P)) ∧
    eval (axy ∘ lowerInitSub 1) (AllZeroHyp.A0 P) =
      a w0V * eval (a ∘ lowerInitSub 1) (A010 P) + a w0V * y * eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) ∧
    eval (axy ∘ lowerInitSub 1) (AllZeroHyp.B1 P) =
      y * (eval (a ∘ lowerInitSub 1) (B101 P) + a w0V * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)) ∧
    lowerZ P id axy 2 =
      -(x * y * (eval (a ∘ lowerInitSub 2) (B101 P) + a w0V * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P))) /
        eval axy (lowerA4 (polyFn P) 2) ∧
    (∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval axy (lowerA4 (polyFn P) m) ≠ 0) ∧
    eval (upperProf P axy 3) (A010 P) ≠ 0 ∧
    upperProf P axy 3 w03SubB = y ∧
    upperProf P axy 3 w13SubB = x ∧
    upperProf P axy 3 (w3Sub 2) = lowerZ P id axy 2 := by
  intro axy
  have hMA := hb.cand.multiAffine
  have hind := step4_xy_indep hMA a x y
  have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
  have he02' : axy e02V = x := by dsimp only [axy]; simp [update_of_ne (by decide : e02V ≠ e12V)]
  have he12' : axy e12V = y := by dsimp only [axy]; simp
  have hA0_L0 : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.A0 P) =
      a w0V * eval (a ∘ lowerInitSub 0) (A010 P) + a w0V * x * eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P) := by
    rw [hb.A0_decomp, hA001]
    simp only [map_add, map_mul, map_zero, eval_X, mul_zero, add_zero, Function.comp,
      show lowerInitSub 0 w23SubB = w0V from by decide, show lowerInitSub 0 (w3Sub 1) = e02V from by decide]
    rw [hw0', he02', hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.A010_dead),
      hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.A011_dead)]
  have hB1_L0 : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.B1 P) =
      x * (eval (a ∘ lowerInitSub 0) (B101 P) + a w0V * eval (a ∘ lowerInitSub 0) (AllZeroHyp.B111 P)) := by
    rw [hb.B1_decomp, hB110]
    simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, Function.comp,
      show lowerInitSub 0 w23SubB = w0V from by decide, show lowerInitSub 0 (w3Sub 1) = e02V from by decide]
    rw [hw0', he02', hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.B101_dead),
      hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.B111_dead)]; ring
  have hA0_L1 : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.A0 P) =
      a w0V * eval (a ∘ lowerInitSub 1) (A010 P) + a w0V * y * eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) := by
    rw [hb.A0_decomp, hA001]
    simp only [map_add, map_mul, map_zero, eval_X, mul_zero, add_zero, Function.comp,
      show lowerInitSub 1 w23SubB = w0V from by decide, show lowerInitSub 1 (w3Sub 1) = e12V from by decide]
    rw [hw0', he12', hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.A010_dead),
      hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.A011_dead)]
  have hB1_L1 : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.B1 P) =
      y * (eval (a ∘ lowerInitSub 1) (B101 P) + a w0V * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)) := by
    rw [hb.B1_decomp, hB110]
    simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, Function.comp,
      show lowerInitSub 1 w23SubB = w0V from by decide, show lowerInitSub 1 (w3Sub 1) = e12V from by decide]
    rw [hw0', he12', hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.B101_dead),
      hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.B111_dead)]; ring
  have hB_L2 : eval (axy ∘ lowerInitSub 2) (topBSub P) =
      x * y * (eval (a ∘ lowerInitSub 2) (B101 P) + a w0V * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P)) := by
    rw [hb.B_eq, hb.B1_decomp, hB110]
    simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, Function.comp,
      show lowerInitSub 2 (w3Sub 0) = e02V from by decide, show lowerInitSub 2 w23SubB = w0V from by decide,
      show lowerInitSub 2 (w3Sub 1) = e12V from by decide]
    rw [hw0', he02', he12', hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead hb.B101_dead),
      hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead hb.B111_dead)]; ring
  have hZ2_xy : lowerZ P id axy 2 =
      -(x * y * (eval (a ∘ lowerInitSub 2) (B101 P) + a w0V * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P))) /
        eval axy (lowerA4 (polyFn P) 2) := by
    rw [lowerZ_id_eq hMA, hB_L2, ← eval_rename (k := lowerInitSub 2) (g := axy), ← lowerA4_eq_rename_topASub hMA]
  have hA234_xy : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval axy (lowerA4 (polyFn P) m) ≠ 0 := fun m h0 h1 ↦ by
    rcases (by decide : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) m with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact hA2xy
    · dsimp only [axy]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 3 (by decide : e12V.1 3 = true),
        comp_update_lower_of_bit_true 3 (by decide : e02V.1 3 = true), ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact haA3
    · dsimp only [axy]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e12V.1 4 = true),
        comp_update_lower_of_bit_true 4 (by decide : e02V.1 4 = true), ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact haA4
  have hG3xy : eval (upperProf P axy 3) (A010 P) ≠ 0 := by
    have hA_other : ∀ k : Fin 5, k ≠ 3 → eval axy (lowerA4 (polyFn P) k) ≠ 0 := fun k hk ↦ by
      rcases (by decide : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) k with rfl | rfl | rfl | rfl | rfl
      · exact hA0xy
      · exact hA1xy
      · exact hA234_xy 2 (by decide) (by decide)
      · exact absurd rfl hk
      · exact hA234_xy 4 (by decide) (by decide)
    rw [eval_clearedUpperEval 3 hb.A010_deg axy hA_other] at hclG3xy
    exact right_ne_zero_of_mul hclG3xy
  have hU3_w03 : upperProf P axy 3 w03SubB = y := by
    rw [upperProf_eq_of_lt_eq P axy 3 w03SubB e12V (by decide) (by decide), he12']
  have hU3_w13 : upperProf P axy 3 w13SubB = x := by
    rw [upperProf_eq_of_lt_eq P axy 3 w13SubB e02V (by decide) (by decide), he02']
  have hU3_y2 : upperProf P axy 3 (w3Sub 2) = lowerZ P id axy 2 := by
    rw [show w3Sub 2 = upSlot 3 2 from by decide, upperProf_upSlot P axy (by decide)]
  exact ⟨hA0_L0, hB1_L0, hA0_L1, hB1_L1, hZ2_xy, hA234_xy, hG3xy, hU3_w03, hU3_w13, hU3_y2⟩

set_option maxHeartbeats 1200000 in
/-- **Step 4, Case `mA` Part 2a (`§7.1.2`):** Rules out `u₃ ∣ q(b, u₂, u₃)`. -/
private theorem step4_mA_q0_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hB110 : B110 P = 0) (hA001 : A001 P = 0) (hFne : B101 P ≠ 0) (hGne : A010 P ≠ 0)
    {p q : MvPolynomial NonTop4 K} (hpd : ∀ v, p.degreeOf v ≤ 1) (hqd : ∀ v, q.degreeOf v ≤ 1)
    (hqne : q ≠ 0) (hpS : p.vars ⊆ S3) (hqS : q.vars ⊆ S3)
    (hcop : ∀ d : MvPolynomial NonTop4 K, d ∣ p → d ∣ q → IsUnit d)
    (hqb11 : q * AllZeroHyp.B111 P = p * B101 P)
    (hq1_a11 : rename (shiftS3 1) q * AllZeroHyp.A011 P = rename (shiftS3 1) p * A010 P)
    (hq2_A110 : rename (shiftS3 2) q * AllZeroHyp.A110 P = rename (shiftS3 2) p * A010 P)
    (hq3_A101 : rename (shiftS3 3) q * AllZeroHyp.A101 P = rename (shiftS3 3) p * B101 P)
    (hq_A111 : q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q * AllZeroHyp.A111 P =
      rename (shiftS3 1) q * rename (shiftS3 2) q * p * rename (shiftS3 3) p * B101 P +
      q * rename (shiftS3 3) q * rename (shiftS3 1) p * rename (shiftS3 2) p * A010 P) :
    evalZeroVar (w1Sub 3) q ≠ 0 := by
  intro hq0_zero
  have hMA := hb.cand.multiAffine
  set F := B101 P; set G := A010 P
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  let q1 := pderiv (w1Sub 3) q
  let p0 := evalZeroVar (w1Sub 3) p; let p1 := pderiv (w1Sub 3) p
  have hq_fac : q = X (w1Sub 3) * q1 := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hqd (w1Sub 3)) hq0_zero
  have hp_dec : p = p0 + X (w1Sub 3) * p1 := by
    have h := eq_X_mul_pderiv_add_evalZeroVar (hpd (w1Sub 3)); linear_combination h
  have hq1_ne : q1 ≠ 0 := fun h0 ↦ hqne (by rw [hq_fac, h0, mul_zero])
  have hp0_ne : p0 ≠ 0 := fun h0 ↦ by
    have hp_fac : p = X (w1Sub 3) * p1 := by rw [hp_dec, h0, zero_add]
    have hu : IsUnit (X (w1Sub 3) : MvPolynomial NonTop4 K) := hcop (X (w1Sub 3)) ⟨p1, hp_fac⟩ ⟨q1, hq_fac⟩
    obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have := congrArg (pderiv (w1Sub 3)) hc; simp [pderiv_X_self, pderiv_C] at this
  have hq1S : q1.vars ⊆ ({bSubB, w1Sub 2} : Finset NonTop4) :=
    S2_subset_of_not_u3 (fun v hv ↦ hqS (vars_pderiv_sub _ _ hv)) (notMem_vars_pderiv_of_degreeOf_le_one (hqd (w1Sub 3)))
  have hp0S : p0.vars ⊆ ({bSubB, w1Sub 2} : Finset NonTop4) :=
    S2_subset_of_not_u3 (fun v hv ↦ hpS (by by_contra hn; exact notMem_vars_ez_of_notMem _ _ _ hn hv)) (notMem_vars_evalZeroVar _ _)
  have hp1S : p1.vars ⊆ ({bSubB, w1Sub 2} : Finset NonTop4) :=
    S2_subset_of_not_u3 (fun v hv ↦ hpS (vars_pderiv_sub _ _ hv)) (notMem_vars_pderiv_of_degreeOf_le_one (hpd (w1Sub 3)))
  have hq1_deg : ∀ v, q1.degreeOf v ≤ 1 := deg_le_one_pd hqd _
  let G_open : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, lowerA4 (polyFn P) m) * X w0V * X e02V * X e12V *
    rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
    rename (lowerInitSub 0) G * rename (lowerInitSub 1) G * rename (lowerInitSub 2) G *
    clearedUpperEval P 2 F * clearedUpperEval P 2 G * clearedUpperEval P 3 G *
    (∏ k : Fin 4, clearedUpperEval P 2 (rename (shiftS3 k) q)) *
    clearedUpperEval P 3 q * clearedUpperEval P 3 (rename (shiftS3 1) q1) *
    clearedUpperEval P 3 (rename (shiftS3 2) q1) * clearedUpperEval P 3 (rename (shiftS3 3) q1) *
    rename (lowerInitSub 1) (rename (shiftS3 1) q) *
    (rename (lowerInitSub 0) F + X w0V * rename (lowerInitSub 0) (AllZeroHyp.B111 P)) *
    (rename (lowerInitSub 1) F + X w0V * rename (lowerInitSub 1) (AllZeroHyp.B111 P)) *
    (rename (lowerInitSub 2) F + X w0V * rename (lowerInitSub 2) (AllZeroHyp.B111 P))
  have hG_open_ne : G_open ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (X_ne_zero _)) (X_ne_zero _)) (X_ne_zero _))
      (rename_lowerInitSub_ne_zero 0 hb.hA0ne)) (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
      (rename_lowerInitSub_ne_zero 0 hGne)) (rename_lowerInitSub_ne_zero 1 hGne)) (rename_lowerInitSub_ne_zero 2 hGne))
      (clearedUpperEval_ne_zero hb.cand 2 hb.B101_deg hFne)) (clearedUpperEval_ne_zero hb.cand 2 hb.A010_deg hGne))
      (clearedUpperEval_ne_zero hb.cand 3 hb.A010_deg hGne))
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ clearedUpperEval_ne_zero hb.cand 2 (deg_le_one_rename_shiftS3 k hqd hqS) (rename_shiftS3_ne_zero k hqS hqne)))
      (clearedUpperEval_ne_zero hb.cand 3 hqd hqne))
      (clearedUpperEval_ne_zero hb.cand 3 (deg_le_one_rename_shiftS3 1 hq1_deg (S2_subset_S3 hq1S)) (rename_shiftS3_ne_zero 1 (S2_subset_S3 hq1S) hq1_ne)))
      (clearedUpperEval_ne_zero hb.cand 3 (deg_le_one_rename_shiftS3 2 hq1_deg (S2_subset_S3 hq1S)) (rename_shiftS3_ne_zero 2 (S2_subset_S3 hq1S) hq1_ne)))
      (clearedUpperEval_ne_zero hb.cand 3 (deg_le_one_rename_shiftS3 3 hq1_deg (S2_subset_S3 hq1S)) (rename_shiftS3_ne_zero 3 (S2_subset_S3 hq1S) hq1_ne)))
      (rename_lowerInitSub_ne_zero 1 (rename_shiftS3_ne_zero 1 hqS hqne)))
      (step4_mA_FB_ne_zero hb hFne 0 (Or.inl rfl))) (step4_mA_FB_ne_zero hb hFne 1 (Or.inr (Or.inl rfl))))
      (step4_mA_FB_ne_zero hb hFne 2 (Or.inr (Or.inr rfl)))
  have hId_L1 :
      rename (directInit 2) (rename (shiftS3 1) p) * rename (directInit 3) (rename (shiftS3 1) q1) *
        rename (lowerInitSub 1) (rename (shiftS3 1) q) -
      rename (directInit 2) (rename (shiftS3 1) q) * rename (directInit 3) (rename (shiftS3 1) p1) *
        rename (lowerInitSub 1) (rename (shiftS3 1) q) +
      rename (directInit 2) (rename (shiftS3 1) q) * rename (directInit 3) (rename (shiftS3 1) p0) *
        rename (lowerInitSub 1) (rename (shiftS3 1) p) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_open_ne fun a ha ↦ ?_
    simp only [G_open, map_mul, map_add, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haA', hw0⟩, _⟩, _⟩,
      _⟩, _⟩, hGL0⟩, hGL1⟩, hGL2⟩, hclF2⟩, hclG2⟩, hclG3⟩, hclqU2⟩,
      hclq0U3⟩, hclq1_1U3⟩, hclq1_2U3⟩, hclq1_3U3⟩, hq1_shL1⟩, hFB0⟩, hFB1⟩, hFB2⟩ := ha
    rw [← eval_rename] at hq1_shL1
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp haA') m (Finset.mem_univ m)
    rw [eval_clearedUpperEval 2 hb.B101_deg a (fun k _ ↦ haA k)] at hclF2
    rw [eval_clearedUpperEval 2 hb.A010_deg a (fun k _ ↦ haA k)] at hclG2
    rw [eval_clearedUpperEval 3 hqd a (fun k _ ↦ haA k)] at hclq0U3
    rw [eval_clearedUpperEval 3 (deg_le_one_rename_shiftS3 1 hq1_deg (S2_subset_S3 hq1S)) a (fun k _ ↦ haA k)] at hclq1_1U3
    rw [eval_clearedUpperEval 3 (deg_le_one_rename_shiftS3 2 hq1_deg (S2_subset_S3 hq1S)) a (fun k _ ↦ haA k)] at hclq1_2U3
    rw [eval_clearedUpperEval 3 (deg_le_one_rename_shiftS3 3 hq1_deg (S2_subset_S3 hq1S)) a (fun k _ ↦ haA k)] at hclq1_3U3
    have hF2 := right_ne_zero_of_mul hclF2; have hG2 := right_ne_zero_of_mul hclG2
    have hq0U3 := right_ne_zero_of_mul hclq0U3
    have hq1_1U3 := right_ne_zero_of_mul hclq1_1U3; have hq1_2U3 := right_ne_zero_of_mul hclq1_2U3; have hq1_3U3 := right_ne_zero_of_mul hclq1_3U3
    have hqU2 : ∀ k : Fin 4, eval (upperProf P a 2) (rename (shiftS3 k) q) ≠ 0 := fun k ↦ by
      have hk := (Finset.prod_ne_zero_iff.mp hclqU2) k (Finset.mem_univ k)
      rw [eval_clearedUpperEval 2 (deg_le_one_rename_shiftS3 k hqd hqS) a (fun j _ ↦ haA j)] at hk
      exact right_ne_zero_of_mul hk
    let d1L0 := eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P) / eval (a ∘ lowerInitSub 0) G
    let d1L1 := eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) p) / eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) q)
    let c0n := (eval (a ∘ lowerInitSub 0) F + a w0V * eval (a ∘ lowerInitSub 0) (AllZeroHyp.B111 P)) / (a w0V * eval (a ∘ lowerInitSub 0) G)
    let c1n := (eval (a ∘ lowerInitSub 1) F + a w0V * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)) / (a w0V * eval (a ∘ lowerInitSub 1) G)
    let FB2 := eval (a ∘ lowerInitSub 2) F + a w0V * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P)
    let dU2 : Fin 4 → K := fun k ↦ eval (upperProf P a 2) (rename (shiftS3 k) p) / eval (upperProf P a 2) (rename (shiftS3 k) q)
    let d0U3 := eval (upperProf P a 3) p / eval (upperProf P a 3) q
    let r10 := eval (upperProf P a 3) (rename (shiftS3 1) p0) / eval (upperProf P a 3) (rename (shiftS3 1) q1)
    let r11 := eval (upperProf P a 3) (rename (shiftS3 1) p1) / eval (upperProf P a 3) (rename (shiftS3 1) q1)
    let r20 := eval (upperProf P a 3) (rename (shiftS3 2) p0) / eval (upperProf P a 3) (rename (shiftS3 2) q1)
    let r21 := eval (upperProf P a 3) (rename (shiftS3 2) p1) / eval (upperProf P a 3) (rename (shiftS3 2) q1)
    let r30 := eval (upperProf P a 3) (rename (shiftS3 3) p0) / eval (upperProf P a 3) (rename (shiftS3 3) q1)
    let r31 := eval (upperProf P a 3) (rename (shiftS3 3) p1) / eval (upperProf P a 3) (rename (shiftS3 3) q1)
    have ha11_1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) = d1L1 * eval (a ∘ lowerInitSub 1) G := by
      have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 1)) hq1_a11
      simp only [map_mul] at h1; dsimp only [d1L1]; field_simp [hq1_shL1]; linear_combination h1
    let D0 : MvPolynomial (Fin 2) K := 1 + C d1L0 * X 0
    let D1 : MvPolynomial (Fin 2) K := 1 + C d1L1 * X 1
    let P2 : MvPolynomial (Fin 2) K :=
      D0 * D1 * C (eval (upperProf P a 2) G * (dU2 0 - d0U3)) +
      D0 * C (c1n * eval (upperProf P a 2) G) * (X 1 * C (dU2 1 - r11) - C r10) +
      D1 * C (c0n * eval (upperProf P a 2) G) * (X 0 * C (dU2 2 - r21) - C r20) -
      C (c0n * c1n * eval (upperProf P a 2) F) *
        (X 0 * X 1 * C (dU2 3 - r31) + C (r30 / FB2) * emb2XY a (lowerA4 (polyFn P) 2))
    let G2 : MvPolynomial (Fin 2) K :=
      X 0 * X 1 * D0 * D1 * emb2XY a (lowerA4 (polyFn P) 0) * emb2XY a (lowerA4 (polyFn P) 1) *
        emb2XY a (lowerA4 (polyFn P) 2) * emb2XY a (clearedUpperEval P 3 G)
    have hG2_ne : G2 ≠ 0 := by
      have hD0_ne : D0 ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [D0] using congrArg (MvPolynomial.eval (fun _ ↦ 0)) h0)
      have hD1_ne : D1 ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [D1] using congrArg (MvPolynomial.eval (fun _ ↦ 0)) h0)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) hD0_ne) hD1_ne)
        (emb2XY_ne_zero a (haA 0))) (emb2XY_ne_zero a (haA 1))) (emb2XY_ne_zero a (haA 2))) (emb2XY_ne_zero a hclG3)
    have hP2_zero : P2 = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG2_ne fun f hf ↦ by
      simp only [G2, D0, D1, map_mul, map_add, map_one, eval_X, eval_C, eval_emb2XY, mul_ne_zero_iff] at hf
      obtain ⟨⟨⟨⟨⟨⟨⟨hx0, hy0⟩, hd0x⟩, hd1y⟩, hA0xy⟩, hA1xy⟩, hA2xy⟩, hclG3xy⟩ := hf
      set x := f 0; set y := f 1; set axy := update (update a e02V x) e12V y
      have hind := step4_xy_indep hMA a x y
      obtain ⟨hA0_L0', hB1_L0, hA0_L1', hB1_L1, hZ2_xy, hA234_xy, hG3xy, hU3_w03, hU3_w13, hU3_y2⟩ :=
        step4_mA_xy_evals hb hB110 hA001 a x y (haA 3) (haA 4) hA0xy hA1xy hA2xy hclG3xy
      have hA0_L0 : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.A0 P) = a w0V * eval (a ∘ lowerInitSub 0) G * (1 + d1L0 * x) := by
        rw [hA0_L0']; dsimp only [d1L0, G]; field_simp [show eval (a ∘ lowerInitSub 0) (A010 P) ≠ 0 from hGL0] <;> ring
      have hA0_L1 : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.A0 P) = a w0V * eval (a ∘ lowerInitSub 1) G * (1 + d1L1 * y) := by
        rw [hA0_L1', ha11_1]; dsimp only [G]; ring
      have hq3_ne : ∀ k : Fin 4, eval (upperProf P axy 3) (rename (shiftS3 k) q) ≠ 0 := fun k ↦ by
        rcases (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) k with rfl | rfl | rfl | rfl
        · rw [rename_shiftS3_zero]
          have hno := S3_no_u3_targets hqS
          have hqS12 : q.vars ⊆ S12 := by have h0 := shiftS3_vars_subset_S12 0 hqS; rw [rename_shiftS3_zero] at h0; exact h0
          rw [hind.2.1 hqS12 hno.1 hno.2.1 hno.2.2]; exact hq0U3
        · rw [hq_fac, map_mul, rename_X, map_mul, eval_X, show shiftS3 1 (w1Sub 3) = w03SubB from by decide, hU3_w03,
            hind.2.1 (shiftS3_vars_subset_S12 1 (S2_subset_S3 hq1S)) (shiftS3_S2_no_u3_targets 1 hq1S).1 (shiftS3_S2_no_u3_targets 1 hq1S).2.1 (shiftS3_S2_no_u3_targets 1 hq1S).2.2]
          exact mul_ne_zero hy0 hq1_1U3
        · rw [hq_fac, map_mul, rename_X, map_mul, eval_X, show shiftS3 2 (w1Sub 3) = w13SubB from by decide, hU3_w13,
            hind.2.1 (shiftS3_vars_subset_S12 2 (S2_subset_S3 hq1S)) (shiftS3_S2_no_u3_targets 2 hq1S).1 (shiftS3_S2_no_u3_targets 2 hq1S).2.1 (shiftS3_S2_no_u3_targets 2 hq1S).2.2]
          exact mul_ne_zero hx0 hq1_2U3
        · rw [hq_fac, map_mul, rename_X, map_mul, eval_X, show shiftS3 3 (w1Sub 3) = w3Sub 2 from by decide, hU3_y2, hZ2_xy,
            hind.2.1 (shiftS3_vars_subset_S12 3 (S2_subset_S3 hq1S)) (shiftS3_S2_no_u3_targets 3 hq1S).1 (shiftS3_S2_no_u3_targets 3 hq1S).2.1 (shiftS3_S2_no_u3_targets 3 hq1S).2.2]
          exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hx0 hy0) hFB2)) hA2xy) hq1_3U3
      have h4 := step4_mA_e01_4 hb hB110 hA001 hpS hqS hqb11 hq1_a11 hq2_A110 hq3_A101 hq_A111 3 (Or.inl rfl) axy
        hA234_xy (by rw [hA0_L0]; exact mul_ne_zero (mul_ne_zero hw0 hGL0) hd0x)
        (by rw [hA0_L1]; exact mul_ne_zero (mul_ne_zero hw0 hGL1) hd1y)
        (by rw [hB1_L0]; exact mul_ne_zero hx0 hFB0) (by rw [hB1_L1]; exact mul_ne_zero hy0 hFB1)
        (by rw [hind.1 (vars_subset_S12_of_dead hb.B101_dead)]; exact hF2)
        (by rw [hind.1 (vars_subset_S12_of_dead hb.A010_dead)]; exact hG2)
        hG3xy (fun k ↦ by rw [hind.1 (shiftS3_vars_subset_S12 k hqS)]; exact hqU2 k) hq3_ne
      dsimp only at h4
      have hU3_d0 : eval (upperProf P axy 3) (rename (shiftS3 0) p) / eval (upperProf P axy 3) (rename (shiftS3 0) q) = d0U3 := by
        rw [rename_shiftS3_zero, rename_shiftS3_zero]
        have hnoP := S3_no_u3_targets hpS; have hnoQ := S3_no_u3_targets hqS
        have hpS12 : p.vars ⊆ S12 := by have h0 := shiftS3_vars_subset_S12 0 hpS; rw [rename_shiftS3_zero] at h0; exact h0
        have hqS12 : q.vars ⊆ S12 := by have h0 := shiftS3_vars_subset_S12 0 hqS; rw [rename_shiftS3_zero] at h0; exact h0
        rw [hind.2.1 hpS12 hnoP.1 hnoP.2.1 hnoP.2.2, hind.2.1 hqS12 hnoQ.1 hnoQ.2.1 hnoQ.2.2]
      have hU3_d1 : eval (upperProf P axy 3) (rename (shiftS3 1) p) / eval (upperProf P axy 3) (rename (shiftS3 1) q) = r10 / y + r11 := by
        rw [hp_dec, hq_fac, map_add, map_mul, map_mul, rename_X, show shiftS3 1 (w1Sub 3) = w03SubB from by decide,
          map_add, map_mul, map_mul, eval_X, hU3_w03,
          hind.2.1 (shiftS3_vars_subset_S12 1 (S2_subset_S3 hp0S)) (shiftS3_S2_no_u3_targets 1 hp0S).1 (shiftS3_S2_no_u3_targets 1 hp0S).2.1 (shiftS3_S2_no_u3_targets 1 hp0S).2.2,
          hind.2.1 (shiftS3_vars_subset_S12 1 (S2_subset_S3 hp1S)) (shiftS3_S2_no_u3_targets 1 hp1S).1 (shiftS3_S2_no_u3_targets 1 hp1S).2.1 (shiftS3_S2_no_u3_targets 1 hp1S).2.2,
          hind.2.1 (shiftS3_vars_subset_S12 1 (S2_subset_S3 hq1S)) (shiftS3_S2_no_u3_targets 1 hq1S).1 (shiftS3_S2_no_u3_targets 1 hq1S).2.1 (shiftS3_S2_no_u3_targets 1 hq1S).2.2]
        exact frac_lin_div _ _ _ _ hy0 hq1_1U3
      have hU3_d2 : eval (upperProf P axy 3) (rename (shiftS3 2) p) / eval (upperProf P axy 3) (rename (shiftS3 2) q) = r20 / x + r21 := by
        rw [hp_dec, hq_fac, map_add, map_mul, map_mul, rename_X, show shiftS3 2 (w1Sub 3) = w13SubB from by decide,
          map_add, map_mul, map_mul, eval_X, hU3_w13,
          hind.2.1 (shiftS3_vars_subset_S12 2 (S2_subset_S3 hp0S)) (shiftS3_S2_no_u3_targets 2 hp0S).1 (shiftS3_S2_no_u3_targets 2 hp0S).2.1 (shiftS3_S2_no_u3_targets 2 hp0S).2.2,
          hind.2.1 (shiftS3_vars_subset_S12 2 (S2_subset_S3 hp1S)) (shiftS3_S2_no_u3_targets 2 hp1S).1 (shiftS3_S2_no_u3_targets 2 hp1S).2.1 (shiftS3_S2_no_u3_targets 2 hp1S).2.2,
          hind.2.1 (shiftS3_vars_subset_S12 2 (S2_subset_S3 hq1S)) (shiftS3_S2_no_u3_targets 2 hq1S).1 (shiftS3_S2_no_u3_targets 2 hq1S).2.1 (shiftS3_S2_no_u3_targets 2 hq1S).2.2]
        exact frac_lin_div _ _ _ _ hx0 hq1_2U3
      have hU3_d3 : eval (upperProf P axy 3) (rename (shiftS3 3) p) / eval (upperProf P axy 3) (rename (shiftS3 3) q) =
          -(r30 / FB2) * eval axy (lowerA4 (polyFn P) 2) / (x * y) + r31 := by
        rw [hp_dec, hq_fac, map_add, map_mul, map_mul, rename_X, show shiftS3 3 (w1Sub 3) = w3Sub 2 from by decide,
          map_add, map_mul, map_mul, eval_X, hU3_y2, hZ2_xy,
          hind.2.1 (shiftS3_vars_subset_S12 3 (S2_subset_S3 hp0S)) (shiftS3_S2_no_u3_targets 3 hp0S).1 (shiftS3_S2_no_u3_targets 3 hp0S).2.1 (shiftS3_S2_no_u3_targets 3 hp0S).2.2,
          hind.2.1 (shiftS3_vars_subset_S12 3 (S2_subset_S3 hp1S)) (shiftS3_S2_no_u3_targets 3 hp1S).1 (shiftS3_S2_no_u3_targets 3 hp1S).2.1 (shiftS3_S2_no_u3_targets 3 hp1S).2.2,
          hind.2.1 (shiftS3_vars_subset_S12 3 (S2_subset_S3 hq1S)) (shiftS3_S2_no_u3_targets 3 hq1S).1 (shiftS3_S2_no_u3_targets 3 hq1S).2.1 (shiftS3_S2_no_u3_targets 3 hq1S).2.2,
          frac_lin_div_rat _ _ _ _ _ (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hx0 hy0) hFB2)) hA2xy hq1_3U3]
        have h1 : ∀ u v c d : K, u * v / -(c * d) = -(u / d) * v / c := fun u v c d ↦ by
          rw [div_neg, mul_comm c d, ← div_div, mul_div_right_comm, ← neg_div, ← neg_mul]
        exact congrArg (· + r31) (h1 r30 (eval axy (lowerA4 (polyFn P) 2)) (x * y) FB2)
      have hc0_xy : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.B1 P) / eval (axy ∘ lowerInitSub 0) (AllZeroHyp.A0 P) =
          x * c0n / (1 + d1L0 * x) := by
        rw [hB1_L0, hA0_L0]; dsimp only [c0n, F, G, x]; field_simp [hw0, show eval (a ∘ lowerInitSub 0) (A010 P) ≠ 0 from hGL0, hd0x] <;> ring
      have hc1_xy : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (axy ∘ lowerInitSub 1) (AllZeroHyp.A0 P) =
          y * c1n / (1 + d1L1 * y) := by
        rw [hB1_L1, hA0_L1]; dsimp only [c1n, F, G, y]; field_simp [hw0, show eval (a ∘ lowerInitSub 1) (A010 P) ≠ 0 from hGL1, hd1y] <;> ring
      have hdU2_eq (k : Fin 4) :
          eval (upperProf P a 2) (rename (shiftS3 k) p) / eval (upperProf P a 2) (rename (shiftS3 k) q) = dU2 k := rfl
      rw [hc0_xy, hc1_xy, hind.1 (vars_subset_S12_of_dead hb.A010_dead),
        hind.1 (vars_subset_S12_of_dead hb.B101_dead),
        hind.1 (shiftS3_vars_subset_S12 0 hpS), hind.1 (shiftS3_vars_subset_S12 0 hqS),
        hind.1 (shiftS3_vars_subset_S12 1 hpS), hind.1 (shiftS3_vars_subset_S12 1 hqS),
        hind.1 (shiftS3_vars_subset_S12 2 hpS), hind.1 (shiftS3_vars_subset_S12 2 hqS),
        hind.1 (shiftS3_vars_subset_S12 3 hpS), hind.1 (shiftS3_vars_subset_S12 3 hqS),
        hdU2_eq 0, hdU2_eq 1, hdU2_eq 2, hdU2_eq 3,
        hU3_d0, hU3_d1, hU3_d2, hU3_d3] at h4
      simp only [P2, D0, D1, map_sub, map_add, map_mul, map_one, eval_X, eval_C, eval_emb2XY]
      dsimp only [F, G, axy, x, y] at h4 ⊢
      exact field_clear_mA_q0 (f 0) (f 1) d1L0 d1L1 c0n c1n _ _ FB2 _ (dU2 0) (dU2 1) (dU2 2) (dU2 3)
        d0U3 r10 r11 r20 r21 r30 r31 hx0 hy0 hd0x hd1y hFB2 h4
    have hA2_0y (y : K) : eval ![0, y] (emb2XY a (lowerA4 (polyFn P) 2)) =
        a w0V * eval (a ∘ lowerInitSub 2) G * (1 + d1L1 * y) := by
      rw [step4_mA_eval_A2_0y hb hA001 a y]
      have ha11_2 : eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P) = d1L1 * eval (a ∘ lowerInitSub 2) G := by
        have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 2)) hq1_a11
        simp only [map_mul, ← eval_L1_shift1_eq_L2_shift1 hqS a, ← eval_L1_shift1_eq_L2_shift1 hpS a] at h1
        dsimp only [d1L1]; field_simp [hq1_shL1]; linear_combination h1
      rw [ha11_2]; dsimp only [G]; ring
    have hev0 := congrArg (MvPolynomial.eval ![0, (0 : K)]) hP2_zero
    have hev1 := congrArg (MvPolynomial.eval ![0, (1 : K)]) hP2_zero
    simp only [P2, D0, D1, map_zero, map_sub, map_add, map_mul, map_one, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hA2_0y] at hev0 hev1
    have hdiff : c1n * eval (upperProf P a 2) G * (dU2 1 - r11 + d1L1 * r10) = 0 := by
      linear_combination hev1 - (1 + d1L1) * hev0
    have hrat : dU2 1 - r11 + d1L1 * r10 = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (div_ne_zero hFB1 (mul_ne_zero hw0 hGL1)) hG2)
    simp only [map_add, map_sub, map_mul]
    rw [eval_rename (k := lowerInitSub 1), eval_rename (k := lowerInitSub 1),
      ← eval_upperProf_eq_rename_directInit (P := P) 2 a (directInit_lt_shift1 hpS 2 (Or.inl rfl)),
      ← eval_upperProf_eq_rename_directInit (P := P) 2 a (directInit_lt_shift1 hqS 2 (Or.inl rfl)),
      ← eval_upperProf_eq_rename_directInit (P := P) 3 a (directInit_lt_shift1 (S2_subset_S3 hq1S) 3 (Or.inr (Or.inl rfl))),
      ← eval_upperProf_eq_rename_directInit (P := P) 3 a (directInit_lt_shift1 (S2_subset_S3 hp1S) 3 (Or.inr (Or.inl rfl))),
      ← eval_upperProf_eq_rename_directInit (P := P) 3 a (directInit_lt_shift1 (S2_subset_S3 hp0S) 3 (Or.inr (Or.inl rfl)))]
    have hq2_1 := hqU2 1
    dsimp only [dU2, r11, r10, d1L1] at hrat
    suffices h : eval (upperProf P a 2) (rename (shiftS3 1) p) * eval (upperProf P a 3) (rename (shiftS3 1) q1) *
        eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) q) -
      eval (upperProf P a 2) (rename (shiftS3 1) q) * eval (upperProf P a 3) (rename (shiftS3 1) p1) *
        eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) q) +
      eval (upperProf P a 2) (rename (shiftS3 1) q) * eval (upperProf P a 3) (rename (shiftS3 1) p0) *
        eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) p) =
      eval (upperProf P a 2) (rename (shiftS3 1) q) * eval (upperProf P a 3) (rename (shiftS3 1) q1) *
        eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) q) *
        (eval (upperProf P a 2) (rename (shiftS3 1) p) / eval (upperProf P a 2) (rename (shiftS3 1) q) -
          eval (upperProf P a 3) (rename (shiftS3 1) p1) / eval (upperProf P a 3) (rename (shiftS3 1) q1) +
          eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) p) / eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) q) *
            (eval (upperProf P a 3) (rename (shiftS3 1) p0) / eval (upperProf P a 3) (rename (shiftS3 1) q1))) by
      rw [h, hrat, mul_zero]
    field_simp [hq2_1, hq1_1U3, hq1_shL1] <;> ring
  let v0 : InitialVertex 4 := lowerInitSub 1 w03SubB
  have hv0_2 : v0.1 2 = false := by decide
  have hv0_3 : v0.1 3 = false := by decide
  have h0 := congrArg (evalZeroVar v0) hId_L1
  have hL1q0 : evalZeroVar v0 (rename (lowerInitSub 1) (rename (shiftS3 1) q)) = 0 := by
    rw [hq_fac, map_mul, rename_X, show shiftS3 1 (w1Sub 3) = w03SubB from by decide, map_mul, rename_X,
      map_mul, evalZeroVar_X_self, zero_mul]
  have hL1p0 : evalZeroVar v0 (rename (lowerInitSub 1) (rename (shiftS3 1) p)) =
      rename (lowerInitSub 1) (rename (shiftS3 1) p0) := by
    rw [hp_dec, map_add, map_mul, rename_X, show shiftS3 1 (w1Sub 3) = w03SubB from by decide,
      map_add, map_mul, rename_X, map_add, map_mul, evalZeroVar_X_self, zero_mul, add_zero]
    refine evalZeroVar_eq_self_of_notMem fun hm ↦ ?_
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) _ hm)
    exact (shiftS3_S2_no_u3_targets 1 hp0S).1 (lowerInitSub_injective 1 huv ▸ hu)
  rw [map_zero, map_add, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
    hL1q0, hL1p0, mul_zero, mul_zero, sub_self, zero_add,
    evalZeroVar_eq_self_of_notMem (notMem_vars_rename_directInit_of_bit_false 2 (directInit_lt_shift1 hqS 2 (Or.inl rfl)) hv0_2),
    evalZeroVar_eq_self_of_notMem (notMem_vars_rename_directInit_of_bit_false 3 (directInit_lt_shift1 (S2_subset_S3 hp0S) 3 (Or.inr (Or.inl rfl))) hv0_3)] at h0
  exact mul_ne_zero (mul_ne_zero
    (rename_directInit_ne_zero 2 (directInit_lt_shift1 hqS 2 (Or.inl rfl)) (rename_shiftS3_ne_zero 1 hqS hqne))
    (rename_directInit_ne_zero 3 (directInit_lt_shift1 (S2_subset_S3 hp0S) 3 (Or.inr (Or.inl rfl))) (rename_shiftS3_ne_zero 1 (S2_subset_S3 hp0S) hp0_ne)))
    (rename_lowerInitSub_ne_zero 1 (rename_shiftS3_ne_zero 1 (S2_subset_S3 hp0S) hp0_ne)) h0

set_option maxHeartbeats 1200000 in
/-- Helper for `step4_mA_const_d`: from `(mA-e01-4)` at `r = 3` and `(x, y) = (0, 0)`,
proves `rename (directInit 2) p * rename (directInit 3) q = rename (directInit 2) q * rename (directInit 3) p`! -/
private theorem step4_mA_U2_eq_U3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hB110 : B110 P = 0) (hA001 : A001 P = 0) (hFne : B101 P ≠ 0) (hGne : A010 P ≠ 0)
    {p q : MvPolynomial NonTop4 K} (hpd : ∀ v, p.degreeOf v ≤ 1) (hqd : ∀ v, q.degreeOf v ≤ 1)
    (hqne : q ≠ 0) (hpS : p.vars ⊆ S3) (hqS : q.vars ⊆ S3)
    (hq0_ne : evalZeroVar (w1Sub 3) q ≠ 0)
    (hqb11 : q * AllZeroHyp.B111 P = p * B101 P)
    (hq1_a11 : rename (shiftS3 1) q * AllZeroHyp.A011 P = rename (shiftS3 1) p * A010 P)
    (hq2_A110 : rename (shiftS3 2) q * AllZeroHyp.A110 P = rename (shiftS3 2) p * A010 P)
    (hq3_A101 : rename (shiftS3 3) q * AllZeroHyp.A101 P = rename (shiftS3 3) p * B101 P)
    (hq_A111 : q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q * AllZeroHyp.A111 P =
      rename (shiftS3 1) q * rename (shiftS3 2) q * p * rename (shiftS3 3) p * B101 P +
      q * rename (shiftS3 3) q * rename (shiftS3 1) p * rename (shiftS3 2) p * A010 P) :
    rename (directInit 2) p * rename (directInit 3) q = rename (directInit 2) q * rename (directInit 3) p := by
  have hMA := hb.cand.multiAffine
  set F := B101 P; set G := A010 P
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  let q0 := evalZeroVar (w1Sub 3) q; let q1 := pderiv (w1Sub 3) q
  let p0 := evalZeroVar (w1Sub 3) p; let p1 := pderiv (w1Sub 3) p
  have hq_dec : q = q0 + X (w1Sub 3) * q1 := by have h := eq_X_mul_pderiv_add_evalZeroVar (hqd (w1Sub 3)); linear_combination h
  have hp_dec : p = p0 + X (w1Sub 3) * p1 := by have h := eq_X_mul_pderiv_add_evalZeroVar (hpd (w1Sub 3)); linear_combination h
  have hq0S : q0.vars ⊆ ({bSubB, w1Sub 2} : Finset NonTop4) :=
    S2_subset_of_not_u3 (fun v hv ↦ hqS (by by_contra hn; exact notMem_vars_ez_of_notMem _ _ _ hn hv)) (notMem_vars_evalZeroVar _ _)
  have hq1S : q1.vars ⊆ ({bSubB, w1Sub 2} : Finset NonTop4) :=
    S2_subset_of_not_u3 (fun v hv ↦ hqS (vars_pderiv_sub _ _ hv)) (notMem_vars_pderiv_of_degreeOf_le_one (hqd (w1Sub 3)))
  have hp0S : p0.vars ⊆ ({bSubB, w1Sub 2} : Finset NonTop4) :=
    S2_subset_of_not_u3 (fun v hv ↦ hpS (by by_contra hn; exact notMem_vars_ez_of_notMem _ _ _ hn hv)) (notMem_vars_evalZeroVar _ _)
  have hp1S : p1.vars ⊆ ({bSubB, w1Sub 2} : Finset NonTop4) :=
    S2_subset_of_not_u3 (fun v hv ↦ hpS (vars_pderiv_sub _ _ hv)) (notMem_vars_pderiv_of_degreeOf_le_one (hpd (w1Sub 3)))
  have hq0_deg : ∀ v, q0.degreeOf v ≤ 1 := deg_le_one_ez hqd _
  let G_op : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, lowerA4 (polyFn P) m) * X w0V *
    rename (lowerInitSub 0) G * rename (lowerInitSub 1) G * rename (lowerInitSub 2) G *
    clearedUpperEval P 2 F * clearedUpperEval P 2 G * clearedUpperEval P 3 G *
    (∏ k : Fin 4, clearedUpperEval P 2 (rename (shiftS3 k) q)) *
    (∏ k : Fin 4, clearedUpperEval P 3 (rename (shiftS3 k) q)) *
    clearedUpperEval P 3 (rename (shiftS3 1) q0) * clearedUpperEval P 3 (rename (shiftS3 2) q0) *
    clearedUpperEval P 3 (rename (shiftS3 3) q0) *
    (rename (lowerInitSub 0) F + X w0V * rename (lowerInitSub 0) (AllZeroHyp.B111 P)) *
    (rename (lowerInitSub 1) F + X w0V * rename (lowerInitSub 1) (AllZeroHyp.B111 P))
  have hG_op_ne : G_op ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (X_ne_zero _))
    (rename_lowerInitSub_ne_zero 0 hGne)) (rename_lowerInitSub_ne_zero 1 hGne)) (rename_lowerInitSub_ne_zero 2 hGne))
    (clearedUpperEval_ne_zero hb.cand 2 hb.B101_deg hFne)) (clearedUpperEval_ne_zero hb.cand 2 hb.A010_deg hGne))
    (clearedUpperEval_ne_zero hb.cand 3 hb.A010_deg hGne))
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ clearedUpperEval_ne_zero hb.cand 2 (deg_le_one_rename_shiftS3 k hqd hqS) (rename_shiftS3_ne_zero k hqS hqne)))
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ clearedUpperEval_ne_zero hb.cand 3 (deg_le_one_rename_shiftS3 k hqd hqS) (rename_shiftS3_ne_zero k hqS hqne)))
    (clearedUpperEval_ne_zero hb.cand 3 (deg_le_one_rename_shiftS3 1 hq0_deg (S2_subset_S3 hq0S)) (rename_shiftS3_ne_zero 1 (S2_subset_S3 hq0S) hq0_ne)))
    (clearedUpperEval_ne_zero hb.cand 3 (deg_le_one_rename_shiftS3 2 hq0_deg (S2_subset_S3 hq0S)) (rename_shiftS3_ne_zero 2 (S2_subset_S3 hq0S) hq0_ne)))
    (clearedUpperEval_ne_zero hb.cand 3 (deg_le_one_rename_shiftS3 3 hq0_deg (S2_subset_S3 hq0S)) (rename_shiftS3_ne_zero 3 (S2_subset_S3 hq0S) hq0_ne)))
    (step4_mA_FB_ne_zero hb hFne 0 (Or.inl rfl))) (step4_mA_FB_ne_zero hb hFne 1 (Or.inr (Or.inl rfl)))
  apply sub_eq_zero.mp; refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_op_ne fun a ha ↦ ?_
  simp only [G_op, map_mul, map_add, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haA', hw0⟩, hGL0⟩, hGL1⟩, hGL2⟩, hclF2⟩, hclG2⟩, hclG3⟩, hclqU2⟩,
    hclqU3⟩, hclq0_1U3⟩, hclq0_2U3⟩, hclq0_3U3⟩, hFB0⟩, hFB1⟩ := ha
  have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
    (Finset.prod_ne_zero_iff.mp haA') m (Finset.mem_univ m)
  rw [eval_clearedUpperEval 2 hb.B101_deg a (fun k _ ↦ haA k)] at hclF2
  rw [eval_clearedUpperEval 2 hb.A010_deg a (fun k _ ↦ haA k)] at hclG2
  rw [eval_clearedUpperEval 3 (deg_le_one_rename_shiftS3 1 hq0_deg (S2_subset_S3 hq0S)) a (fun k _ ↦ haA k)] at hclq0_1U3
  rw [eval_clearedUpperEval 3 (deg_le_one_rename_shiftS3 2 hq0_deg (S2_subset_S3 hq0S)) a (fun k _ ↦ haA k)] at hclq0_2U3
  rw [eval_clearedUpperEval 3 (deg_le_one_rename_shiftS3 3 hq0_deg (S2_subset_S3 hq0S)) a (fun k _ ↦ haA k)] at hclq0_3U3
  have hF2 := right_ne_zero_of_mul hclF2; have hG2 := right_ne_zero_of_mul hclG2
  have hq0_1U3 := right_ne_zero_of_mul hclq0_1U3; have hq0_2U3 := right_ne_zero_of_mul hclq0_2U3; have hq0_3U3 := right_ne_zero_of_mul hclq0_3U3
  have hqU2 : ∀ k : Fin 4, eval (upperProf P a 2) (rename (shiftS3 k) q) ≠ 0 := fun k ↦ by
    have hk := (Finset.prod_ne_zero_iff.mp hclqU2) k (Finset.mem_univ k)
    rw [eval_clearedUpperEval 2 (deg_le_one_rename_shiftS3 k hqd hqS) a (fun j _ ↦ haA j)] at hk
    exact right_ne_zero_of_mul hk
  have hqU3 : ∀ k : Fin 4, eval (upperProf P a 3) (rename (shiftS3 k) q) ≠ 0 := fun k ↦ by
    have hk := (Finset.prod_ne_zero_iff.mp hclqU3) k (Finset.mem_univ k)
    rw [eval_clearedUpperEval 3 (deg_le_one_rename_shiftS3 k hqd hqS) a (fun j _ ↦ haA j)] at hk
    exact right_ne_zero_of_mul hk
  let d1L0 := eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P) / eval (a ∘ lowerInitSub 0) G
  let d1L1 := eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) / eval (a ∘ lowerInitSub 1) G
  let c0n := (eval (a ∘ lowerInitSub 0) F + a w0V * eval (a ∘ lowerInitSub 0) (AllZeroHyp.B111 P)) / (a w0V * eval (a ∘ lowerInitSub 0) G)
  let c1n := (eval (a ∘ lowerInitSub 1) F + a w0V * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)) / (a w0V * eval (a ∘ lowerInitSub 1) G)
  let FB2 := eval (a ∘ lowerInitSub 2) F + a w0V * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P)
  let dU2 : Fin 4 → K := fun k ↦ eval (upperProf P a 2) (rename (shiftS3 k) p) / eval (upperProf P a 2) (rename (shiftS3 k) q)
  let d0U3 := eval (upperProf P a 3) p / eval (upperProf P a 3) q
  let D0 : MvPolynomial (Fin 2) K := 1 + C d1L0 * X 0
  let D1 : MvPolynomial (Fin 2) K := 1 + C d1L1 * X 1
  let Q1 : MvPolynomial (Fin 2) K := C (eval (upperProf P a 3) (rename (shiftS3 1) q0)) + C (eval (upperProf P a 3) (rename (shiftS3 1) q1)) * X 1
  let P1 : MvPolynomial (Fin 2) K := C (eval (upperProf P a 3) (rename (shiftS3 1) p0)) + C (eval (upperProf P a 3) (rename (shiftS3 1) p1)) * X 1
  let Q2 : MvPolynomial (Fin 2) K := C (eval (upperProf P a 3) (rename (shiftS3 2) q0)) + C (eval (upperProf P a 3) (rename (shiftS3 2) q1)) * X 0
  let P2m : MvPolynomial (Fin 2) K := C (eval (upperProf P a 3) (rename (shiftS3 2) p0)) + C (eval (upperProf P a 3) (rename (shiftS3 2) p1)) * X 0
  let A2p : MvPolynomial (Fin 2) K := emb2XY a (lowerA4 (polyFn P) 2)
  let Q3 : MvPolynomial (Fin 2) K := C (eval (upperProf P a 3) (rename (shiftS3 3) q0)) * A2p - C (eval (upperProf P a 3) (rename (shiftS3 3) q1) * FB2) * X 0 * X 1
  let P3m : MvPolynomial (Fin 2) K := C (eval (upperProf P a 3) (rename (shiftS3 3) p0)) * A2p - C (eval (upperProf P a 3) (rename (shiftS3 3) p1) * FB2) * X 0 * X 1
  let Poly : MvPolynomial (Fin 2) K :=
    D0 * D1 * Q1 * Q2 * Q3 * C (eval (upperProf P a 2) G * (dU2 0 - d0U3)) +
    X 1 * C (c1n * eval (upperProf P a 2) G) * D0 * Q2 * Q3 * (C (dU2 1) * Q1 - P1) +
    X 0 * C (c0n * eval (upperProf P a 2) G) * D1 * Q1 * Q3 * (C (dU2 2) * Q2 - P2m) -
    X 0 * X 1 * C (c0n * c1n * eval (upperProf P a 2) F) * Q1 * Q2 * (C (dU2 3) * Q3 - P3m)
  let G2 : MvPolynomial (Fin 2) K :=
    X 0 * X 1 * D0 * D1 * Q1 * Q2 * Q3 *
      emb2XY a (lowerA4 (polyFn P) 0) * emb2XY a (lowerA4 (polyFn P) 1) * A2p * emb2XY a (clearedUpperEval P 3 G)
  have hA2_00 : eval (fun _ ↦ 0) A2p = a w0V * eval (a ∘ lowerInitSub 2) G := step4_mA_eval_A2_00 hb hA001 a
  have hG2_ne : G2 ≠ 0 := by
    have hne0 (R : MvPolynomial (Fin 2) K) (h : eval (fun _ ↦ 0) R ≠ 0) : R ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
      (hne0 D0 (by simp [D0]))) (hne0 D1 (by simp [D1])))
      (hne0 Q1 (by simp [Q1, hq0_1U3]))) (hne0 Q2 (by simp [Q2, hq0_2U3])))
      (hne0 Q3 (by simp only [Q3, map_sub, map_mul, eval_C, eval_X, mul_zero, sub_zero, hA2_00]; exact mul_ne_zero hq0_3U3 (mul_ne_zero hw0 hGL2))))
      (emb2XY_ne_zero a (haA 0))) (emb2XY_ne_zero a (haA 1))) (emb2XY_ne_zero a (haA 2))) (emb2XY_ne_zero a hclG3)
  have hPoly0 : Poly = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG2_ne fun f hf ↦ by
    simp only [G2, D0, D1, A2p, map_mul, map_sub, map_add, map_one, eval_X, eval_C, eval_emb2XY, mul_ne_zero_iff] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx0, hy0⟩, hd0x⟩, hd1y⟩, hq1xy⟩, hq2xy⟩, hq3xy⟩, hA0xy⟩, hA1xy⟩, hA2xy⟩, hclG3xy⟩ := hf
    set x := f 0; set y := f 1; set axy := update (update a e02V x) e12V y
    have hind := step4_xy_indep hMA a x y
    obtain ⟨hA0_L0', hB1_L0, hA0_L1', hB1_L1, hZ2_xy, hA234_xy, hG3xy, hU3_w03, hU3_w13, hU3_y2⟩ :=
      step4_mA_xy_evals hb hB110 hA001 a x y (haA 3) (haA 4) hA0xy hA1xy hA2xy hclG3xy
    have hA0_L0 : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.A0 P) = a w0V * eval (a ∘ lowerInitSub 0) G * (1 + d1L0 * x) := by
      rw [hA0_L0']; dsimp only [d1L0, G]; field_simp [show eval (a ∘ lowerInitSub 0) (A010 P) ≠ 0 from hGL0] <;> ring
    have hA0_L1 : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.A0 P) = a w0V * eval (a ∘ lowerInitSub 1) G * (1 + d1L1 * y) := by
      rw [hA0_L1']; dsimp only [d1L1, G]; field_simp [show eval (a ∘ lowerInitSub 1) (A010 P) ≠ 0 from hGL1] <;> ring
    have hU3_q1_eq : eval (upperProf P axy 3) (rename (shiftS3 1) q) = eval f Q1 := by
      rw [hq_dec, map_add, map_mul, rename_X, show shiftS3 1 (w1Sub 3) = w03SubB from by decide,
        map_add, map_mul, eval_X, hU3_w03,
        hind.2.1 (shiftS3_vars_subset_S12 1 (S2_subset_S3 hq0S)) (shiftS3_S2_no_u3_targets 1 hq0S).1 (shiftS3_S2_no_u3_targets 1 hq0S).2.1 (shiftS3_S2_no_u3_targets 1 hq0S).2.2,
        hind.2.1 (shiftS3_vars_subset_S12 1 (S2_subset_S3 hq1S)) (shiftS3_S2_no_u3_targets 1 hq1S).1 (shiftS3_S2_no_u3_targets 1 hq1S).2.1 (shiftS3_S2_no_u3_targets 1 hq1S).2.2]
      simp only [Q1, map_add, map_mul, eval_C, eval_X]; ring
    have hU3_p1_eq : eval (upperProf P axy 3) (rename (shiftS3 1) p) = eval f P1 := by
      rw [hp_dec, map_add, map_mul, rename_X, show shiftS3 1 (w1Sub 3) = w03SubB from by decide,
        map_add, map_mul, eval_X, hU3_w03,
        hind.2.1 (shiftS3_vars_subset_S12 1 (S2_subset_S3 hp0S)) (shiftS3_S2_no_u3_targets 1 hp0S).1 (shiftS3_S2_no_u3_targets 1 hp0S).2.1 (shiftS3_S2_no_u3_targets 1 hp0S).2.2,
        hind.2.1 (shiftS3_vars_subset_S12 1 (S2_subset_S3 hp1S)) (shiftS3_S2_no_u3_targets 1 hp1S).1 (shiftS3_S2_no_u3_targets 1 hp1S).2.1 (shiftS3_S2_no_u3_targets 1 hp1S).2.2]
      simp only [P1, map_add, map_mul, eval_C, eval_X]; ring
    have hU3_q2_eq : eval (upperProf P axy 3) (rename (shiftS3 2) q) = eval f Q2 := by
      rw [hq_dec, map_add, map_mul, rename_X, show shiftS3 2 (w1Sub 3) = w13SubB from by decide,
        map_add, map_mul, eval_X, hU3_w13,
        hind.2.1 (shiftS3_vars_subset_S12 2 (S2_subset_S3 hq0S)) (shiftS3_S2_no_u3_targets 2 hq0S).1 (shiftS3_S2_no_u3_targets 2 hq0S).2.1 (shiftS3_S2_no_u3_targets 2 hq0S).2.2,
        hind.2.1 (shiftS3_vars_subset_S12 2 (S2_subset_S3 hq1S)) (shiftS3_S2_no_u3_targets 2 hq1S).1 (shiftS3_S2_no_u3_targets 2 hq1S).2.1 (shiftS3_S2_no_u3_targets 2 hq1S).2.2]
      simp only [Q2, map_add, map_mul, eval_C, eval_X]; ring
    have hU3_p2_eq : eval (upperProf P axy 3) (rename (shiftS3 2) p) = eval f P2m := by
      rw [hp_dec, map_add, map_mul, rename_X, show shiftS3 2 (w1Sub 3) = w13SubB from by decide,
        map_add, map_mul, eval_X, hU3_w13,
        hind.2.1 (shiftS3_vars_subset_S12 2 (S2_subset_S3 hp0S)) (shiftS3_S2_no_u3_targets 2 hp0S).1 (shiftS3_S2_no_u3_targets 2 hp0S).2.1 (shiftS3_S2_no_u3_targets 2 hp0S).2.2,
        hind.2.1 (shiftS3_vars_subset_S12 2 (S2_subset_S3 hp1S)) (shiftS3_S2_no_u3_targets 2 hp1S).1 (shiftS3_S2_no_u3_targets 2 hp1S).2.1 (shiftS3_S2_no_u3_targets 2 hp1S).2.2]
      simp only [P2m, map_add, map_mul, eval_C, eval_X]; ring
    have hU3_q3_eq : eval (upperProf P axy 3) (rename (shiftS3 3) q) = eval f Q3 / eval axy (lowerA4 (polyFn P) 2) := by
      rw [hq_dec, map_add, map_mul, rename_X, show shiftS3 3 (w1Sub 3) = w3Sub 2 from by decide,
        map_add, map_mul, eval_X, hU3_y2, hZ2_xy,
        hind.2.1 (shiftS3_vars_subset_S12 3 (S2_subset_S3 hq0S)) (shiftS3_S2_no_u3_targets 3 hq0S).1 (shiftS3_S2_no_u3_targets 3 hq0S).2.1 (shiftS3_S2_no_u3_targets 3 hq0S).2.2,
        hind.2.1 (shiftS3_vars_subset_S12 3 (S2_subset_S3 hq1S)) (shiftS3_S2_no_u3_targets 3 hq1S).1 (shiftS3_S2_no_u3_targets 3 hq1S).2.1 (shiftS3_S2_no_u3_targets 3 hq1S).2.2]
      simp only [Q3, A2p, map_sub, map_mul, eval_C, eval_X, eval_emb2XY]
      dsimp only [FB2, F, axy, x, y]
      rw [eq_div_iff hA2xy, add_mul, mul_right_comm _ _ (eval (update (update a e02V (f 0)) e12V (f 1)) (lowerA4 (polyFn P) 2)),
        div_mul_cancel₀ _ hA2xy]; ring
    have hU3_p3_eq : eval (upperProf P axy 3) (rename (shiftS3 3) p) = eval f P3m / eval axy (lowerA4 (polyFn P) 2) := by
      rw [hp_dec, map_add, map_mul, rename_X, show shiftS3 3 (w1Sub 3) = w3Sub 2 from by decide,
        map_add, map_mul, eval_X, hU3_y2, hZ2_xy,
        hind.2.1 (shiftS3_vars_subset_S12 3 (S2_subset_S3 hp0S)) (shiftS3_S2_no_u3_targets 3 hp0S).1 (shiftS3_S2_no_u3_targets 3 hp0S).2.1 (shiftS3_S2_no_u3_targets 3 hp0S).2.2,
        hind.2.1 (shiftS3_vars_subset_S12 3 (S2_subset_S3 hp1S)) (shiftS3_S2_no_u3_targets 3 hp1S).1 (shiftS3_S2_no_u3_targets 3 hp1S).2.1 (shiftS3_S2_no_u3_targets 3 hp1S).2.2]
      simp only [P3m, A2p, map_sub, map_mul, eval_C, eval_X, eval_emb2XY]
      dsimp only [FB2, F, axy, x, y]
      rw [eq_div_iff hA2xy, add_mul, mul_right_comm _ _ (eval (update (update a e02V (f 0)) e12V (f 1)) (lowerA4 (polyFn P) 2)),
        div_mul_cancel₀ _ hA2xy]; ring
    have hq3_ne : ∀ k : Fin 4, eval (upperProf P axy 3) (rename (shiftS3 k) q) ≠ 0 := fun k ↦ by
      rcases (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) k with rfl | rfl | rfl | rfl
      · rw [rename_shiftS3_zero]
        have hno := S3_no_u3_targets hqS
        have hqS12 : q.vars ⊆ S12 := by have h0 := shiftS3_vars_subset_S12 0 hqS; rw [rename_shiftS3_zero] at h0; exact h0
        rw [hind.2.1 hqS12 hno.1 hno.2.1 hno.2.2]
        have h0 := hqU3 0; rw [rename_shiftS3_zero] at h0; exact h0
      · rw [hU3_q1_eq]; exact hq1xy
      · rw [hU3_q2_eq]; exact hq2xy
      · rw [hU3_q3_eq]; exact div_ne_zero hq3xy hA2xy
    have h4 := step4_mA_e01_4 hb hB110 hA001 hpS hqS hqb11 hq1_a11 hq2_A110 hq3_A101 hq_A111 3 (Or.inl rfl) axy
      hA234_xy (by rw [hA0_L0]; exact mul_ne_zero (mul_ne_zero hw0 hGL0) hd0x)
      (by rw [hA0_L1]; exact mul_ne_zero (mul_ne_zero hw0 hGL1) hd1y)
      (by rw [hB1_L0]; exact mul_ne_zero hx0 hFB0) (by rw [hB1_L1]; exact mul_ne_zero hy0 hFB1)
      (by rw [hind.1 (vars_subset_S12_of_dead hb.B101_dead)]; exact hF2)
      (by rw [hind.1 (vars_subset_S12_of_dead hb.A010_dead)]; exact hG2)
      hG3xy (fun k ↦ by rw [hind.1 (shiftS3_vars_subset_S12 k hqS)]; exact hqU2 k) hq3_ne
    dsimp only at h4
    have hU3_d0 : eval (upperProf P axy 3) (rename (shiftS3 0) p) / eval (upperProf P axy 3) (rename (shiftS3 0) q) = d0U3 := by
      rw [rename_shiftS3_zero, rename_shiftS3_zero]
      have hnoP := S3_no_u3_targets hpS; have hnoQ := S3_no_u3_targets hqS
      have hpS12 : p.vars ⊆ S12 := by have h0 := shiftS3_vars_subset_S12 0 hpS; rw [rename_shiftS3_zero] at h0; exact h0
      have hqS12 : q.vars ⊆ S12 := by have h0 := shiftS3_vars_subset_S12 0 hqS; rw [rename_shiftS3_zero] at h0; exact h0
      rw [hind.2.1 hpS12 hnoP.1 hnoP.2.1 hnoP.2.2, hind.2.1 hqS12 hnoQ.1 hnoQ.2.1 hnoQ.2.2]
    have hc0_xy : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.B1 P) / eval (axy ∘ lowerInitSub 0) (AllZeroHyp.A0 P) =
        x * c0n / (1 + d1L0 * x) := by
      rw [hB1_L0, hA0_L0]; dsimp only [c0n, F, G, x]; field_simp [hw0, show eval (a ∘ lowerInitSub 0) (A010 P) ≠ 0 from hGL0, hd0x] <;> ring
    have hc1_xy : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (axy ∘ lowerInitSub 1) (AllZeroHyp.A0 P) =
        y * c1n / (1 + d1L1 * y) := by
      rw [hB1_L1, hA0_L1]; dsimp only [c1n, F, G, y]; field_simp [hw0, show eval (a ∘ lowerInitSub 1) (A010 P) ≠ 0 from hGL1, hd1y] <;> ring
    have hdU2_eq (k : Fin 4) :
        eval (upperProf P a 2) (rename (shiftS3 k) p) / eval (upperProf P a 2) (rename (shiftS3 k) q) = dU2 k := rfl
    rw [hc0_xy, hc1_xy, hind.1 (vars_subset_S12_of_dead hb.A010_dead),
      hind.1 (vars_subset_S12_of_dead hb.B101_dead),
      hind.1 (shiftS3_vars_subset_S12 0 hpS), hind.1 (shiftS3_vars_subset_S12 0 hqS),
      hind.1 (shiftS3_vars_subset_S12 1 hpS), hind.1 (shiftS3_vars_subset_S12 1 hqS),
      hind.1 (shiftS3_vars_subset_S12 2 hpS), hind.1 (shiftS3_vars_subset_S12 2 hqS),
      hind.1 (shiftS3_vars_subset_S12 3 hpS), hind.1 (shiftS3_vars_subset_S12 3 hqS),
      hdU2_eq 0, hdU2_eq 1, hdU2_eq 2, hdU2_eq 3,
      hU3_d0, hU3_p1_eq, hU3_q1_eq, hU3_p2_eq, hU3_q2_eq, hU3_p3_eq, hU3_q3_eq] at h4
    simp only [Poly, D0, D1, map_sub, map_add, map_mul, map_one, eval_X, eval_C]
    dsimp only [F, G, axy, x, y] at h4 ⊢
    exact field_clear_mA_U2_U3 (f 0) (f 1) d1L0 d1L1 c0n c1n _ _ _ (dU2 0) (dU2 1) (dU2 2) (dU2 3)
      d0U3 (eval f P1) (eval f Q1) (eval f P2m) (eval f Q2) (eval f P3m) (eval f Q3)
      hd0x hd1y hA2xy hq1xy hq2xy hq3xy h4
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : K))) hPoly0
  simp only [Poly, D0, D1, Q1, Q2, Q3, map_zero, map_sub, map_add, map_mul, map_one, eval_X, eval_C,
    mul_zero, zero_mul, add_zero, sub_zero, one_mul, hA2_00] at h0
  have hd0_eq : dU2 0 = d0U3 := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
    (mul_ne_zero (mul_ne_zero hq0_1U3 hq0_2U3) (mul_ne_zero hq0_3U3 (mul_ne_zero hw0 hGL2))))).resolve_left hG2)
  rw [map_sub, map_mul, map_mul,
    ← eval_upperProf_eq_rename_directInit (P := P) 2 a (directInit_lt_S3 hpS 2 (Or.inl rfl)),
    ← eval_upperProf_eq_rename_directInit (P := P) 2 a (directInit_lt_S3 hqS 2 (Or.inl rfl)),
    ← eval_upperProf_eq_rename_directInit (P := P) 3 a (directInit_lt_S3 hpS 3 (Or.inr (Or.inl rfl))),
    ← eval_upperProf_eq_rename_directInit (P := P) 3 a (directInit_lt_S3 hqS 3 (Or.inr (Or.inl rfl)))]
  have hq2_0 : eval (upperProf P a 2) q ≠ 0 := by have h0 := hqU2 0; rw [rename_shiftS3_zero] at h0; exact h0
  have hq3_0 : eval (upperProf P a 3) q ≠ 0 := by have h0 := hqU3 0; rw [rename_shiftS3_zero] at h0; exact h0
  dsimp only [dU2, d0U3] at hd0_eq; rw [rename_shiftS3_zero, rename_shiftS3_zero] at hd0_eq
  field_simp [hq2_0, hq3_0] at hd0_eq; exact sub_eq_zero.mpr hd0_eq

set_option maxHeartbeats 800000 in
/-- **Step 4, Case `mA` Part 2b (`§7.1.2`):** Proves `p = C d * q` (`d ∈ K` constant)
from `(mA-e01-4)` at `r = 3` and `r = 4`! -/
private theorem step4_mA_const_d [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hB110 : B110 P = 0) (hA001 : A001 P = 0) (hFne : B101 P ≠ 0) (hGne : A010 P ≠ 0)
    {p q : MvPolynomial NonTop4 K} (hpd : ∀ v, p.degreeOf v ≤ 1) (hqd : ∀ v, q.degreeOf v ≤ 1)
    (hqne : q ≠ 0) (hpS : p.vars ⊆ S3) (hqS : q.vars ⊆ S3)
    (hcop : ∀ d : MvPolynomial NonTop4 K, d ∣ p → d ∣ q → IsUnit d)
    (hqb11 : q * AllZeroHyp.B111 P = p * B101 P)
    (hq1_a11 : rename (shiftS3 1) q * AllZeroHyp.A011 P = rename (shiftS3 1) p * A010 P)
    (hq2_A110 : rename (shiftS3 2) q * AllZeroHyp.A110 P = rename (shiftS3 2) p * A010 P)
    (hq3_A101 : rename (shiftS3 3) q * AllZeroHyp.A101 P = rename (shiftS3 3) p * B101 P)
    (hq_A111 : q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q * AllZeroHyp.A111 P =
      rename (shiftS3 1) q * rename (shiftS3 2) q * p * rename (shiftS3 3) p * B101 P +
      q * rename (shiftS3 3) q * rename (shiftS3 1) p * rename (shiftS3 2) p * A010 P) :
    ∃ d : K, p = C d * q := by
  have hMA := hb.cand.multiAffine
  set F := B101 P; set G := A010 P
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  have hshS12 (k : Fin 4) {Q : MvPolynomial NonTop4 K} (hQS : Q.vars ⊆ S3) : (rename (shiftS3 k) Q).vars ⊆ S12 := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename (shiftS3 k) Q hv)
    have hw3 := hQS hw; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hw3
    fin_cases k <;> rcases hw3 with rfl | rfl | rfl <;> decide
  have hq0_ne : evalZeroVar (w1Sub 3) q ≠ 0 :=
    step4_mA_q0_ne hb hB110 hA001 hFne hGne hpd hqd hqne hpS hqS hcop hqb11 hq1_a11 hq2_A110 hq3_A101 hq_A111
  have hFB_ne (m : Fin 5) (hm : m = 0 ∨ m = 1 ∨ m = 2) :
      rename (lowerInitSub m) F + X w0V * rename (lowerInitSub m) (AllZeroHyp.B111 P) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (evalZeroVar w0V) h0
    have hw_not : w0V ∉ (rename (lowerInitSub m) F).vars := fun hm' ↦ by
      obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) F hm')
      have hw0_eq : w0V = lowerInitSub m w23SubB := by rcases hm with rfl | rfl | rfl <;> decide
      exact hb.B101_dead.2.2 ((lowerInitSub_injective m (huw.trans hw0_eq)) ▸ hu)
    rw [map_zero, map_add, map_mul, evalZeroVar_X_self, zero_mul, add_zero, evalZeroVar_eq_self_of_notMem hw_not] at h1
    exact rename_lowerInitSub_ne_zero m hFne h1
  have hU2_eq_U3 : rename (directInit 2) p * rename (directInit 3) q = rename (directInit 2) q * rename (directInit 3) p :=
    step4_mA_U2_eq_U3 hb hB110 hA001 hFne hGne hpd hqd hqne hpS hqS hq0_ne hqb11 hq1_a11 hq2_A110 hq3_A101 hq_A111
  -- Kill `b` and `u₃` from `hU2_eq_U3` via `pderiv (directInit 2 v)`!
  have hkill_var (r : Fin 5) (hr : r = 3 ∨ r = 4) (hEq : rename (directInit 2) p * rename (directInit r) q =
      rename (directInit 2) q * rename (directInit r) p) (v : NonTop4)
      (hv2 : Cube.weight (Fin.insertNth 2 true v.1) < 4) (hvr : (directInit 2 v).1 r = false) :
      v ∉ p.vars ∧ v ∉ q.vars := by
    have hpd_eq := congrArg (pderiv (directInit 2 v)) hEq
    have hnot_rp : directInit 2 v ∉ (rename (directInit r) p).vars :=
      notMem_vars_rename_directInit_of_bit_false r (directInit_lt_S3 hpS r (Or.inr hr)) hvr
    have hnot_rq : directInit 2 v ∉ (rename (directInit r) q).vars :=
      notMem_vars_rename_directInit_of_bit_false r (directInit_lt_S3 hqS r (Or.inr hr)) hvr
    simp only [Derivation.leibniz, smul_eq_mul, pderiv_eq_zero_of_notMem_vars hnot_rp,
      pderiv_eq_zero_of_notMem_vars hnot_rq, mul_zero, zero_add,
      pderiv_rename_directInit 2 (directInit_lt_S3 hpS 2 (Or.inl rfl)) hv2,
      pderiv_rename_directInit 2 (directInit_lt_S3 hqS 2 (Or.inl rfl)) hv2] at hpd_eq
    have hwr0 : rename (directInit 2) (pairWronskian p q v) * rename (directInit r) q = 0 := by
      simp only [pairWronskian, map_sub, map_mul]
      linear_combination rename (directInit 2) q * hpd_eq - rename (directInit 2) (pderiv v q) * hEq
    have hwr_ren : rename (directInit 2) (pairWronskian p q v) = 0 :=
      (mul_eq_zero.mp hwr0).resolve_right (rename_directInit_ne_zero r (directInit_lt_S3 hqS r (Or.inr hr)) hqne)
    have hwr_vars : ∀ w ∈ (pairWronskian p q v).vars, Cube.weight (Fin.insertNth 2 true w.1) < 4 := fun w hw ↦ by
      have hwS : w ∈ S3 := by
        rcases Finset.mem_union.mp (vars_sub_subset _ hw) with h1 | h2
        · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h3 | h4
          · exact hpS (vars_pderiv_sub _ _ h3)
          · exact hqS h4
        · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
          · exact hpS h3
          · exact hqS (vars_pderiv_sub _ _ h4)
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hwS
      rcases hwS with rfl | rfl | rfl <;> decide
    have hwr : pairWronskian p q v = 0 := by
      by_contra hne; exact rename_directInit_ne_zero 2 hwr_vars hne hwr_ren
    exact notMem_vars_of_coprime_pairWronskian_zero hpd hqd hqne hcop hwr
  have hb_not := hkill_var 3 (Or.inl rfl) hU2_eq_U3 bSubB (by decide) (by decide)
  have hu3_not := hkill_var 3 (Or.inl rfl) hU2_eq_U3 (w1Sub 3) (by decide) (by decide)
  -- Now `p, q ∈ K[u₂]` ONLY! Hence `shiftS3 k p, shiftS3 k q` are 100% independent of `(e02V, e12V)` on `U₄`!
  have hS1_sub {R : MvPolynomial NonTop4 K} (hRS : R.vars ⊆ S3) (hb0 : bSubB ∉ R.vars) (hu30 : w1Sub 3 ∉ R.vars) :
      R.vars ⊆ ({w1Sub 2} : Finset NonTop4) := fun v hv ↦ by
    have h1 := hRS hv; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
    rcases h1 with rfl | rfl | rfl
    · exact absurd hv hb0
    · rfl
    · exact absurd hv hu30
  have hp_u2 := hS1_sub hpS hb_not.1 hu3_not.1
  have hq_u2 := hS1_sub hqS hb_not.2 hu3_not.2
  have hU4_indep_xy (a : InitialData 4 K) (x y : K) (k : Fin 4) {R : MvPolynomial NonTop4 K}
      (hRu2 : R.vars ⊆ ({w1Sub 2} : Finset NonTop4)) :
      eval (upperProf P (update (update a e02V x) e12V y) 4) (rename (shiftS3 k) R) =
      eval (upperProf P a 4) (rename (shiftS3 k) R) := by
    have hstep (e : InitialVertex 4) (he : e = e02V ∨ e = e12V) (b : InitialData 4 K) (t : K) :
        eval (upperProf P (update b e t) 4) (rename (shiftS3 k) R) = eval (upperProf P b 4) (rename (shiftS3 k) R) := by
      refine eval_congr_vars fun v hv ↦ ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename (shiftS3 k) R hv)
      have hw2 : w = w1Sub 2 := Finset.mem_singleton.mp (hRu2 hw); subst hw2
      refine upperProf_update_of_avoid hMA (fun hw' h' ↦ ?_) (fun hw' ↦ ?_) b t
      · have hv' : Fin.insertNth 4 true (shiftS3 k (w1Sub 2)).1 = e.1 := congrArg Subtype.val h'
        rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) k with rfl | rfl | rfl | rfl <;>
          rcases he with rfl | rfl <;> exact absurd hv' (by decide)
      · rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) k with rfl | rfl | rfl | rfl
        · exact absurd (by decide : Cube.weight (Fin.insertNth 4 true (shiftS3 0 (w1Sub 2)).1) < 4) hw'
        · exact absurd (by decide : Cube.weight (Fin.insertNth 4 true (shiftS3 1 (w1Sub 2)).1) < 4) hw'
        · exact absurd (by decide : Cube.weight (Fin.insertNth 4 true (shiftS3 2 (w1Sub 2)).1) < 4) hw'
        · have hm : missCoord (Fin.insertNth 4 true (shiftS3 3 (w1Sub 2)).1) = 3 := by decide
          rw [hm]; rcases he with rfl | rfl <;> decide
    rw [hstep e12V (Or.inr rfl), hstep e02V (Or.inl rfl)]
  -- **Step 3: From `(mA-e01-4)` at `r = 4` and `(x, y) = (0, 0)`, prove `d₁(U₂) = d₁(U₄)` → `u₂ ∉ p.vars, q.vars`!**
  have hU2_eq_U4 : rename (directInit 2) p * rename (directInit 4) q = rename (directInit 2) q * rename (directInit 4) p := by
    let G_op4 : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, lowerA4 (polyFn P) m) * X w0V *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G *
      clearedUpperEval P 2 F * clearedUpperEval P 2 G * clearedUpperEval P 4 G *
      (∏ k : Fin 4, clearedUpperEval P 2 (rename (shiftS3 k) q)) *
      (∏ k : Fin 4, clearedUpperEval P 4 (rename (shiftS3 k) q)) *
      (rename (lowerInitSub 0) F + X w0V * rename (lowerInitSub 0) (AllZeroHyp.B111 P)) *
      (rename (lowerInitSub 1) F + X w0V * rename (lowerInitSub 1) (AllZeroHyp.B111 P))
    have hG_op4_ne : G_op4 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (X_ne_zero _))
      (rename_lowerInitSub_ne_zero 0 hGne)) (rename_lowerInitSub_ne_zero 1 hGne))
      (clearedUpperEval_ne_zero hb.cand 2 hb.B101_deg hFne)) (clearedUpperEval_ne_zero hb.cand 2 hb.A010_deg hGne))
      (clearedUpperEval_ne_zero hb.cand 4 hb.A010_deg hGne))
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ clearedUpperEval_ne_zero hb.cand 2 (deg_le_one_rename_shiftS3 k hqd hqS) (rename_shiftS3_ne_zero k hqS hqne)))
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ clearedUpperEval_ne_zero hb.cand 4 (deg_le_one_rename_shiftS3 k hqd hqS) (rename_shiftS3_ne_zero k hqS hqne)))
      (hFB_ne 0 (Or.inl rfl))) (hFB_ne 1 (Or.inr (Or.inl rfl)))
    apply sub_eq_zero.mp; refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_op4_ne fun a ha ↦ ?_
    simp only [G_op4, map_mul, map_add, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haA', hw0⟩, hGL0⟩, hGL1⟩, hclF2⟩, hclG2⟩, hclG4⟩, hclqU2⟩, hclqU4⟩, hFB0⟩, hFB1⟩ := ha
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp haA') m (Finset.mem_univ m)
    rw [eval_clearedUpperEval 2 hb.B101_deg a (fun k _ ↦ haA k)] at hclF2
    rw [eval_clearedUpperEval 2 hb.A010_deg a (fun k _ ↦ haA k)] at hclG2
    have hF2 := right_ne_zero_of_mul hclF2; have hG2 := right_ne_zero_of_mul hclG2
    have hqU2 : ∀ k : Fin 4, eval (upperProf P a 2) (rename (shiftS3 k) q) ≠ 0 := fun k ↦ by
      have hk := (Finset.prod_ne_zero_iff.mp hclqU2) k (Finset.mem_univ k)
      rw [eval_clearedUpperEval 2 (deg_le_one_rename_shiftS3 k hqd hqS) a (fun j _ ↦ haA j)] at hk
      exact right_ne_zero_of_mul hk
    have hqU4 : ∀ k : Fin 4, eval (upperProf P a 4) (rename (shiftS3 k) q) ≠ 0 := fun k ↦ by
      have hk := (Finset.prod_ne_zero_iff.mp hclqU4) k (Finset.mem_univ k)
      rw [eval_clearedUpperEval 4 (deg_le_one_rename_shiftS3 k hqd hqS) a (fun j _ ↦ haA j)] at hk
      exact right_ne_zero_of_mul hk
    let d1L0 := eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P) / eval (a ∘ lowerInitSub 0) G
    let d1L1 := eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) / eval (a ∘ lowerInitSub 1) G
    let c0n := (eval (a ∘ lowerInitSub 0) F + a w0V * eval (a ∘ lowerInitSub 0) (AllZeroHyp.B111 P)) / (a w0V * eval (a ∘ lowerInitSub 0) G)
    let c1n := (eval (a ∘ lowerInitSub 1) F + a w0V * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)) / (a w0V * eval (a ∘ lowerInitSub 1) G)
    let dU : Fin 5 → Fin 4 → K := fun s k ↦ eval (upperProf P a s) (rename (shiftS3 k) p) / eval (upperProf P a s) (rename (shiftS3 k) q)
    let D0 : MvPolynomial (Fin 2) K := 1 + C d1L0 * X 0
    let D1 : MvPolynomial (Fin 2) K := 1 + C d1L1 * X 1
    let Poly4 : MvPolynomial (Fin 2) K :=
      D0 * D1 * C (eval (upperProf P a 2) G * (dU 2 0 - dU 4 0)) +
      X 1 * D0 * C (c1n * eval (upperProf P a 2) G * (dU 2 1 - dU 4 1)) +
      X 0 * D1 * C (c0n * eval (upperProf P a 2) G * (dU 2 2 - dU 4 2)) -
      X 0 * X 1 * C (c0n * c1n * eval (upperProf P a 2) F * (dU 2 3 - dU 4 3))
    let G2 : MvPolynomial (Fin 2) K :=
      X 0 * X 1 * D0 * D1 * emb2XY a (lowerA4 (polyFn P) 0) * emb2XY a (lowerA4 (polyFn P) 1) *
        emb2XY a (lowerA4 (polyFn P) 2) * emb2XY a (clearedUpperEval P 4 G)
    have hG2_ne : G2 ≠ 0 := by
      have hne0 (R : MvPolynomial (Fin 2) K) (h : eval (fun _ ↦ 0) R ≠ 0) : R ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (hne0 D0 (by simp [D0]))) (hne0 D1 (by simp [D1])))
        (emb2XY_ne_zero a (haA 0))) (emb2XY_ne_zero a (haA 1))) (emb2XY_ne_zero a (haA 2))) (emb2XY_ne_zero a hclG4)
    have hPoly4_zero : Poly4 = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG2_ne fun f hf ↦ by
      simp only [G2, D0, D1, map_mul, map_add, map_one, eval_X, eval_C, eval_emb2XY, mul_ne_zero_iff] at hf
      obtain ⟨⟨⟨⟨⟨⟨⟨hx0, hy0⟩, hd0x⟩, hd1y⟩, hA0xy⟩, hA1xy⟩, hA2xy⟩, hclG4xy⟩ := hf
      set x := f 0; set y := f 1; set axy := update (update a e02V x) e12V y
      have hind := step4_xy_indep hMA a x y
      have hA0_L0 : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.A0 P) = a w0V * eval (a ∘ lowerInitSub 0) G * (1 + d1L0 * x) := by
        rw [hb.A0_decomp, hA001]
        simp only [map_add, map_mul, map_zero, eval_X, mul_zero, add_zero, Function.comp,
          show lowerInitSub 0 w23SubB = w0V from by decide, show lowerInitSub 0 (w3Sub 1) = e02V from by decide]
        have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
        have he02' : axy e02V = x := by dsimp only [axy]; simp [update_of_ne (by decide : e02V ≠ e12V)]
        rw [hw0', he02', hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.A010_dead),
          hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.A011_dead)]
        dsimp only [d1L0]; field_simp [hGL0]; ring
      have hB1_L0 : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.B1 P) = x * (eval (a ∘ lowerInitSub 0) F + a w0V * eval (a ∘ lowerInitSub 0) (AllZeroHyp.B111 P)) := by
        rw [hb.B1_decomp, hB110]
        simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, Function.comp,
          show lowerInitSub 0 w23SubB = w0V from by decide, show lowerInitSub 0 (w3Sub 1) = e02V from by decide]
        have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
        have he02' : axy e02V = x := by dsimp only [axy]; simp [update_of_ne (by decide : e02V ≠ e12V)]
        rw [hw0', he02', hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.B101_dead),
          hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.B111_dead)]; ring
      have hA0_L1 : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.A0 P) = a w0V * eval (a ∘ lowerInitSub 1) G * (1 + d1L1 * y) := by
        rw [hb.A0_decomp, hA001]
        simp only [map_add, map_mul, map_zero, eval_X, mul_zero, add_zero, Function.comp,
          show lowerInitSub 1 w23SubB = w0V from by decide, show lowerInitSub 1 (w3Sub 1) = e12V from by decide]
        have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
        have he12' : axy e12V = y := by dsimp only [axy]; simp
        rw [hw0', he12', hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.A010_dead),
          hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.A011_dead)]
        dsimp only [d1L1]; field_simp [hGL1]; ring
      have hB1_L1 : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.B1 P) = y * (eval (a ∘ lowerInitSub 1) F + a w0V * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)) := by
        rw [hb.B1_decomp, hB110]
        simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, Function.comp,
          show lowerInitSub 1 w23SubB = w0V from by decide, show lowerInitSub 1 (w3Sub 1) = e12V from by decide]
        have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
        have he12' : axy e12V = y := by dsimp only [axy]; simp
        rw [hw0', he12', hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.B101_dead),
          hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.B111_dead)]; ring
      have hA234_xy : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval axy (lowerA4 (polyFn P) m) ≠ 0 := fun m h0 h1 ↦ by
        rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl h0
        · exact absurd rfl h1
        · exact hA2xy
        · dsimp only [axy]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 3 (by decide : e12V.1 3 = true),
            comp_update_lower_of_bit_true 3 (by decide : e02V.1 3 = true), ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact haA 3
        · dsimp only [axy]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e12V.1 4 = true),
            comp_update_lower_of_bit_true 4 (by decide : e02V.1 4 = true), ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact haA 4
      have hG4xy : eval (upperProf P axy 4) G ≠ 0 := by
        have hA_other : ∀ k : Fin 5, k ≠ 4 → eval axy (lowerA4 (polyFn P) k) ≠ 0 := fun k hk ↦ by
          rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) k with rfl | rfl | rfl | rfl | rfl
          · exact hA0xy
          · exact hA1xy
          · exact hA234_xy 2 (by decide) (by decide)
          · exact hA234_xy 3 (by decide) (by decide)
          · exact absurd rfl hk
        rw [eval_clearedUpperEval 4 hb.A010_deg axy hA_other] at hclG4xy
        exact right_ne_zero_of_mul hclG4xy
      have h4 := step4_mA_e01_4 hb hB110 hA001 hpS hqS hqb11 hq1_a11 hq2_A110 hq3_A101 hq_A111 4 (Or.inr rfl) axy
        hA234_xy (by rw [hA0_L0]; exact mul_ne_zero (mul_ne_zero hw0 hGL0) hd0x)
        (by rw [hA0_L1]; exact mul_ne_zero (mul_ne_zero hw0 hGL1) hd1y)
        (by rw [hB1_L0]; exact mul_ne_zero hx0 hFB0) (by rw [hB1_L1]; exact mul_ne_zero hy0 hFB1)
        (by rw [hind.1 (vars_subset_S12_of_dead hb.B101_dead)]; exact hF2)
        (by rw [hind.1 (vars_subset_S12_of_dead hb.A010_dead)]; exact hG2)
        hG4xy (fun k ↦ by rw [hind.1 (hshS12 k hqS)]; exact hqU2 k)
        (fun k ↦ by rw [hU4_indep_xy a x y k hq_u2]; exact hqU4 k)
      dsimp only at h4
      have hc0_xy : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.B1 P) / eval (axy ∘ lowerInitSub 0) (AllZeroHyp.A0 P) =
          x * c0n / (1 + d1L0 * x) := by
        rw [hB1_L0, hA0_L0]; dsimp only [c0n, x]; field_simp [hw0, hGL0, hd0x]
      have hc1_xy : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (axy ∘ lowerInitSub 1) (AllZeroHyp.A0 P) =
          y * c1n / (1 + d1L1 * y) := by
        rw [hB1_L1, hA0_L1]; dsimp only [c1n, y]; field_simp [hw0, hGL1, hd1y]
      have hdU_eq (s : Fin 5) (k : Fin 4) :
          eval (upperProf P a s) (rename (shiftS3 k) p) / eval (upperProf P a s) (rename (shiftS3 k) q) = dU s k := rfl
      rw [hc0_xy, hc1_xy, hind.1 (vars_subset_S12_of_dead hb.A010_dead),
        hind.1 (vars_subset_S12_of_dead hb.B101_dead),
        hind.1 (hshS12 0 hpS), hind.1 (hshS12 0 hqS), hind.1 (hshS12 1 hpS), hind.1 (hshS12 1 hqS),
        hind.1 (hshS12 2 hpS), hind.1 (hshS12 2 hqS), hind.1 (hshS12 3 hpS), hind.1 (hshS12 3 hqS),
        hU4_indep_xy a x y 0 hp_u2, hU4_indep_xy a x y 0 hq_u2, hU4_indep_xy a x y 1 hp_u2, hU4_indep_xy a x y 1 hq_u2,
        hU4_indep_xy a x y 2 hp_u2, hU4_indep_xy a x y 2 hq_u2, hU4_indep_xy a x y 3 hp_u2, hU4_indep_xy a x y 3 hq_u2,
        hdU_eq 2 0, hdU_eq 2 1, hdU_eq 2 2, hdU_eq 2 3, hdU_eq 4 0, hdU_eq 4 1, hdU_eq 4 2, hdU_eq 4 3] at h4
      simp only [Poly4, D0, D1, map_sub, map_add, map_mul, map_one, eval_X, eval_C]
      dsimp only [F, G, x, y] at h4 ⊢
      exact field_clear_mA_U2_U4 (f 0) (f 1) d1L0 d1L1 c0n c1n _ _ (dU 2 0) (dU 2 1) (dU 2 2) (dU 2 3)
        (dU 4 0) (dU 4 1) (dU 4 2) (dU 4 3) hd0x hd1y h4
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : K))) hPoly4_zero
    simp only [Poly4, D0, D1, map_zero, map_sub, map_add, map_mul, map_one, eval_X, eval_C,
      mul_zero, zero_mul, add_zero, sub_zero, one_mul] at h0
    have hd0_eq : dU 2 0 = dU 4 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hG2)
    rw [map_sub, map_mul, map_mul,
      ← eval_upperProf_eq_rename_directInit (P := P) 2 a (directInit_lt_S3 hpS 2 (Or.inl rfl)),
      ← eval_upperProf_eq_rename_directInit (P := P) 2 a (directInit_lt_S3 hqS 2 (Or.inl rfl)),
      ← eval_upperProf_eq_rename_directInit (P := P) 4 a (directInit_lt_S3 hpS 4 (Or.inr (Or.inr rfl))),
      ← eval_upperProf_eq_rename_directInit (P := P) 4 a (directInit_lt_S3 hqS 4 (Or.inr (Or.inr rfl)))]
    have hq2_0 : eval (upperProf P a 2) q ≠ 0 := by have h0 := hqU2 0; rw [rename_shiftS3_zero] at h0; exact h0
    have hq4_0 : eval (upperProf P a 4) q ≠ 0 := by have h0 := hqU4 0; rw [rename_shiftS3_zero] at h0; exact h0
    dsimp only [dU] at hd0_eq; rw [rename_shiftS3_zero, rename_shiftS3_zero] at hd0_eq
    field_simp [hq2_0, hq4_0] at hd0_eq; exact sub_eq_zero.mpr hd0_eq
  have hu2_not := hkill_var 4 (Or.inr rfl) hU2_eq_U4 (w1Sub 2) (by decide) (by decide)
  -- **Step 4:** Both `p` and `q` have empty `.vars`, hence are constants!
  have hp_empty : p.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    have h1 := hp_u2 hv; rw [Finset.mem_singleton] at h1; exact hu2_not.1 (h1 ▸ hv)
  have hq_empty : q.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    have h1 := hq_u2 hv; rw [Finset.mem_singleton] at h1; exact hu2_not.2 (h1 ▸ hv)
  have hcp := eq_C_of_vars_empty hp_empty
  have hcq := eq_C_of_vars_empty hq_empty
  have hcq_ne : q.coeff 0 ≠ 0 := fun h0 ↦ hqne (by rw [hcq, h0, map_zero])
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  have h1 : (C (p.coeff 0 / q.coeff 0) * C (q.coeff 0) : MvPolynomial NonTop4 K) = C (p.coeff 0) := by
    rw [← map_mul, div_mul_cancel₀ _ hcq_ne]
  exact hcp.trans (h1.symm.trans (congrArg (C (p.coeff 0 / q.coeff 0) * ·) hcq.symm))

/-- **Step 4, Case `mA` Kill (`§7.1`):** Completely eliminates Case `mA` (`B₁,₁₀ = A₀,₀₁ = 0`). -/
theorem step4_case_mA_kill [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hB110 : B110 P = 0) (hA001 : A001 P = 0) (hFne : B101 P ≠ 0) (hGne : A010 P ≠ 0) :
    False := by
  obtain ⟨p, q, hpd, hqd, hqne, hpS, hqS, hcop, hqb11, hq1_a11, hq2_A110, hq3_A101, hq_A111⟩ :=
    step4_mA_closed_form hb hB110 hA001 hFne hGne
  obtain ⟨d, hd⟩ := step4_mA_const_d hb hB110 hA001 hFne hGne hpd hqd hqne hpS hqS hcop hqb11 hq1_a11 hq2_A110 hq3_A101 hq_A111
  have hb11 : AllZeroHyp.B111 P = C d * B101 P := by
    rw [hd, mul_comm (C d), mul_assoc] at hqb11; exact mul_left_cancel₀ hqne hqb11
  have ha11 : AllZeroHyp.A011 P = C d * A010 P := by
    rw [hd, map_mul, rename_C, mul_comm (C d), mul_assoc] at hq1_a11
    exact mul_left_cancel₀ (rename_shiftS3_ne_zero 1 hqS hqne) hq1_a11
  have h110 : AllZeroHyp.A110 P = C d * A010 P := by
    rw [hd, map_mul, rename_C, mul_comm (C d), mul_assoc] at hq2_A110
    exact mul_left_cancel₀ (rename_shiftS3_ne_zero 2 hqS hqne) hq2_A110
  have h101 : AllZeroHyp.A101 P = C d * B101 P := by
    rw [hd, map_mul, rename_C, mul_comm (C d), mul_assoc] at hq3_A101
    exact mul_left_cancel₀ (rename_shiftS3_ne_zero 3 hqS hqne) hq3_A101
  have h111 : AllZeroHyp.A111 P = C d * C d * B101 P + C d * C d * A010 P := by
    have hqprod_ne : q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hqne (rename_shiftS3_ne_zero 1 hqS hqne))
        (rename_shiftS3_ne_zero 2 hqS hqne)) (rename_shiftS3_ne_zero 3 hqS hqne)
    rw [hd, map_mul, rename_C, map_mul, rename_C, map_mul, rename_C] at hq_A111
    have hfac : (q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q) *
        (AllZeroHyp.A111 P - (C d * C d * B101 P + C d * C d * A010 P)) = 0 := by linear_combination hq_A111
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hqprod_ne)
  have hB_form : topBSub P = X (w3Sub 0) * X (w3Sub 1) * (1 + C d * X w23SubB) * B101 P := by
    rw [hb.B_eq, hb.B1_decomp, hB110, hb11]; ring
  have hA_form : topASub P = X w23SubB * (1 + C d * X (w3Sub 0)) * (1 + C d * X (w3Sub 1)) * A010 P + C d * topBSub P := by
    rw [hb.A_eq, hb.A0_decomp, hb.A1_decomp, hA001, ha11, h110, h101, h111, hB_form]; ring
  exact monomial_mA_const_kill hb.cand hb.hBs1 hb.B101_deg hb.A010_deg hFne hGne
    (vars_subset_S12_of_dead hb.B101_dead) (vars_subset_S12_of_dead hb.A010_dead) d hB_form hA_form

/-! ### Section 3: Step 4, Case `mB` (`B₁,₀₁ = A₀,₁₀ = 0`, `F := B₁,₁₀ ≠ 0`, `G := A₀,₀₁ ≠ 0`) -/

private theorem pderiv_rename_shiftS3 [Infinite K] (k : Fin 4) {Q : MvPolynomial NonTop4 K}
    (hQS : Q.vars ⊆ S3) {v : NonTop4} (hvS : v ∈ S3) (hQd : Q.degreeOf v ≤ 1) :
    pderiv (shiftS3 k v) (rename (shiftS3 k) Q) = rename (shiftS3 k) (pderiv v Q) := by
  have hdec : rename (shiftS3 k) Q =
      X (shiftS3 k v) * rename (shiftS3 k) (pderiv v Q) + rename (shiftS3 k) (evalZeroVar v Q) := by
    have h1 := congrArg (rename (shiftS3 k)) (eq_X_mul_pderiv_add_evalZeroVar hQd)
    simpa only [map_add, map_mul, rename_X] using h1
  have hnot_pd : shiftS3 k v ∉ (rename (shiftS3 k) (pderiv v Q)).vars := fun hm ↦ by
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename (shiftS3 k) _ hm)
    have hweq : w = v := shiftS3_injOn k (hQS (vars_pderiv_sub _ _ hw)) hvS heq
    exact notMem_vars_pderiv_of_degreeOf_le_one hQd (hweq ▸ hw)
  have hnot_ez : shiftS3 k v ∉ (rename (shiftS3 k) (evalZeroVar v Q)).vars := fun hm ↦ by
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename (shiftS3 k) _ hm)
    have hwQ : w ∈ Q.vars := by
      by_contra hnot; exact notMem_vars_ez_of_notMem _ _ _ hnot hw
    have hweq : w = v := shiftS3_injOn k (hQS hwQ) hvS heq
    exact notMem_vars_evalZeroVar v Q (hweq ▸ hw)
  rw [hdec, map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hnot_pd,
    pderiv_eq_zero_of_notMem_vars hnot_ez]
  simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one]

set_option maxHeartbeats 800000 in
/-- **Step 4, Case `mB` Closed Form (`§7.2.1`):** From `(M1)` and `(M2)` (`r = 2`), produces
coprime multiaffine `p, q ∈ K[S₃]` (`q ≠ 0`) with:
- `q * A011 = p * G`
- `(shiftS3 1 q) * B111 = (shiftS3 1 p) * F`
- `(shiftS3 2 q) * A101 = (shiftS3 2 p) * G`
- `(shiftS3 3 q) * A110 = (shiftS3 3 p) * F`
- `q * q₁ * q₂ * q₃ * A111 = q * q₂ * p₁ * p₃ * F + q₁ * q₃ * p * p₂ * G`. -/
private theorem step4_mB_closed_form [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hB101 : B101 P = 0) (hA010 : A010 P = 0) (hFne : B110 P ≠ 0) (hGne : A001 P ≠ 0) :
    ∃ p q : MvPolynomial NonTop4 K,
      (∀ v, p.degreeOf v ≤ 1) ∧ (∀ v, q.degreeOf v ≤ 1) ∧ q ≠ 0 ∧
      p.vars ⊆ S3 ∧ q.vars ⊆ S3 ∧ (∀ d : MvPolynomial NonTop4 K, d ∣ p → d ∣ q → IsUnit d) ∧
      q * AllZeroHyp.A011 P = p * A001 P ∧
      rename (shiftS3 1) q * AllZeroHyp.B111 P = rename (shiftS3 1) p * B110 P ∧
      rename (shiftS3 2) q * AllZeroHyp.A101 P = rename (shiftS3 2) p * A001 P ∧
      rename (shiftS3 3) q * AllZeroHyp.A110 P = rename (shiftS3 3) p * B110 P ∧
      q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q * AllZeroHyp.A111 P =
        q * rename (shiftS3 2) q * rename (shiftS3 1) p * rename (shiftS3 3) p * B110 P +
        rename (shiftS3 1) q * rename (shiftS3 3) q * p * rename (shiftS3 2) p * A001 P := by
  have hMA := hb.cand.multiAffine
  set F := B110 P; set G := A001 P
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  have hB1_ne : AllZeroHyp.B1 P ≠ 0 := hb.B1_ne
  -- **Step 1:** From `clearedM1_xyz_eq_zero` at `[x²]`, extract `c₁(L₀) = c₁(L₁)` and `c₁(U₀) = d₁(L₁)`.
  have hM1_out :
      (rename (lowerInitSub 0) (AllZeroHyp.A011 P) * rename (lowerInitSub 1) G =
        rename (lowerInitSub 1) (AllZeroHyp.A011 P) * rename (lowerInitSub 0) G) ∧
      (∀ a : InitialData 4 K,
        (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P) ≠ 0 → eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0 →
        eval (a ∘ lowerInitSub 0) F ≠ 0 → eval (a ∘ lowerInitSub 1) F ≠ 0 → eval (a ∘ lowerInitSub 2) F ≠ 0 →
        eval (a ∘ lowerInitSub 0) G ≠ 0 → eval (a ∘ lowerInitSub 1) G ≠ 0 → eval (a ∘ lowerInitSub 2) G ≠ 0 →
        eval (upperProf P a 0) F ≠ 0 → eval (upperProf P a 0) G ≠ 0 →
        eval (upperProf P a 1) F ≠ 0 → eval (upperProf P a 1) G ≠ 0 →
        eval (upperProf P a 0) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 1) F =
          eval (upperProf P a 0) G * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)) := by
    have hM1_pt (a : InitialData 4 K)
        (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
        (hA0_0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P) ≠ 0)
        (hA0_1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0)
        (hFL0 : eval (a ∘ lowerInitSub 0) F ≠ 0) (hFL1 : eval (a ∘ lowerInitSub 1) F ≠ 0)
        (hFL2 : eval (a ∘ lowerInitSub 2) F ≠ 0) (hGL0 : eval (a ∘ lowerInitSub 0) G ≠ 0)
        (hGL1 : eval (a ∘ lowerInitSub 1) G ≠ 0) (hGL2 : eval (a ∘ lowerInitSub 2) G ≠ 0)
        (hFU0 : eval (upperProf P a 0) F ≠ 0) (hGU0 : eval (upperProf P a 0) G ≠ 0)
        (hFU1 : eval (upperProf P a 1) F ≠ 0) (hGU1 : eval (upperProf P a 1) G ≠ 0) :
        eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 1) G =
          eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 0) G ∧
        eval (upperProf P a 0) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 1) F =
          eval (upperProf P a 0) G * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P) := by
      -- For fixed `(y, z)`, `clearedM1_xyz_eq_zero` has factor `-x² * y² * z² * (G_L2 + z a11_L2) * (F_L2 + y b11_L2)`;
      -- divide by `x²` via univariate polynomial in `x` evaluated at `x = 0`!
      have hbil : ∀ y z : K,
          eval (a ∘ lowerInitSub 0) F * eval (upperProf P a 1) F *
            (eval (a ∘ lowerInitSub 1) G + z * eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P)) *
            (eval (upperProf P a 0) G + y * eval (upperProf P a 0) (AllZeroHyp.A011 P)) -
          eval (upperProf P a 0) F * eval (upperProf P a 1) G *
            (eval (a ∘ lowerInitSub 0) G + z * eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P)) *
            (eval (a ∘ lowerInitSub 1) F + y * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)) = 0 := by
        -- Show the polynomial `Q(y, z) := LHS` vanishes on the open locus where `y, z, G_L2+z a11_L2, F_L2+y b11_L2 ≠ 0`!
        let Qyz : MvPolynomial (Fin 2) K :=
          C (eval (a ∘ lowerInitSub 0) F * eval (upperProf P a 1) F) *
            (C (eval (a ∘ lowerInitSub 1) G) + X 1 * C (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P))) *
            (C (eval (upperProf P a 0) G) + X 0 * C (eval (upperProf P a 0) (AllZeroHyp.A011 P))) -
          C (eval (upperProf P a 0) F * eval (upperProf P a 1) G) *
            (C (eval (a ∘ lowerInitSub 0) G) + X 1 * C (eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P))) *
            (C (eval (a ∘ lowerInitSub 1) F) + X 0 * C (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)))
        let Gyz : MvPolynomial (Fin 2) K := X 0 * X 1 *
          (C (eval (a ∘ lowerInitSub 2) G) + X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P))) *
          (C (eval (a ∘ lowerInitSub 2) F) + X 0 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P)))
        have hGyz_ne : Gyz ≠ 0 := by
          have h1 : (C (eval (a ∘ lowerInitSub 2) G) + X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P)) : MvPolynomial (Fin 2) K) ≠ 0 :=
            fun h0 ↦ hGL2 (by have := congrArg (MvPolynomial.eval (fun _ ↦ 0)) h0; simpa using this)
          have h2 : (C (eval (a ∘ lowerInitSub 2) F) + X 0 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P)) : MvPolynomial (Fin 2) K) ≠ 0 :=
            fun h0 ↦ hFL2 (by have := congrArg (MvPolynomial.eval (fun _ ↦ 0)) h0; simpa using this)
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) h1) h2
        have hQ0 : Qyz = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGyz_ne fun f hf ↦ by
          simp only [Gyz, map_mul, map_add, eval_X, eval_C, mul_ne_zero_iff] at hf
          obtain ⟨⟨⟨hy0, hz0⟩, hA2nz⟩, hB2nz⟩ := hf
          set y := f 0; set z := f 1
          -- Build univariate `Px` from `clearedM1_xyz_eq_zero` divided by `-x² * y * z * B1_L2`:
          set A0L2 := y * (eval (a ∘ lowerInitSub 2) G + z * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P))
          set B1L2 := z * (eval (a ∘ lowerInitSub 2) F + y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P))
          set A1L2 := z * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) + y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) +
            z * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P)
          let D2p : Polynomial K := Polynomial.C A0L2 + Polynomial.C A1L2 * Polynomial.X
          let Px : Polynomial K :=
            (Polynomial.C (eval (a ∘ lowerInitSub 0) F) + Polynomial.C (eval (a ∘ lowerInitSub 0) (AllZeroHyp.B111 P)) * Polynomial.X) *
            Polynomial.C (eval (a ∘ lowerInitSub 1) G + z * eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P)) *
            Polynomial.C (eval (upperProf P a 0) G + y * eval (upperProf P a 0) (AllZeroHyp.A011 P)) *
            (D2p * Polynomial.C (eval (upperProf P a 1) F) - Polynomial.C (B1L2 * eval (upperProf P a 1) (AllZeroHyp.B111 P)) * Polynomial.X) -
            Polynomial.C (eval (a ∘ lowerInitSub 1) F + y * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)) *
            Polynomial.C (eval (a ∘ lowerInitSub 0) G + z * eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P)) *
            (D2p * Polynomial.C (eval (upperProf P a 0) F) - Polynomial.C (B1L2 * eval (upperProf P a 0) (AllZeroHyp.B111 P)) * Polynomial.X) *
            (Polynomial.C (eval (upperProf P a 1) G) + Polynomial.C (eval (upperProf P a 1) (AllZeroHyp.A011 P)) * Polynomial.X)
          have hPx0 : Px = 0 := poly_eq_zero_of_eval_zero_outside Px Polynomial.X Polynomial.X_ne_zero fun x hx ↦ by
            have hx0 : x ≠ 0 := by simpa using hx
            have hM1 := clearedM1_xyz_eq_zero hb a hA0_0 hA0_1 haA x y z
            dsimp only at hM1; rw [hB101, hA010] at hM1; simp only [map_zero, mul_zero, zero_mul, add_zero, zero_add] at hM1
            have hfac : (-x ^ 2 * y * z * B1L2) * Px.eval x = 0 := by
              simp only [Px, D2p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
                Polynomial.eval_C, Polynomial.eval_X]
              dsimp only [A0L2, B1L2, A1L2]; linear_combination hM1
            exact (mul_eq_zero.mp hfac).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hx0)) hy0) hz0) (mul_ne_zero hz0 hB2nz))
          have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hPx0
          simp only [Px, D2p, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, sub_zero] at h0
          have hfac : A0L2 * eval f Qyz = 0 := by
            simp only [Qyz, map_sub, map_mul, map_add, eval_X, eval_C]; linear_combination h0
          exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hy0 hA2nz)
        intro y z; have h0 := congrArg (MvPolynomial.eval ![y, z]) hQ0
        simpa only [Qyz, map_zero, map_sub, map_mul, map_add, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one] using h0
      obtain ⟨h00, h10, h01, _⟩ := bilinear_eq_zero_coeffs
        (c00 := eval (a ∘ lowerInitSub 0) F * eval (upperProf P a 1) F * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 0) G -
          eval (upperProf P a 0) F * eval (upperProf P a 1) G * eval (a ∘ lowerInitSub 0) G * eval (a ∘ lowerInitSub 1) F)
        (c10 := eval (a ∘ lowerInitSub 0) F * eval (upperProf P a 1) F * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 0) (AllZeroHyp.A011 P) -
          eval (upperProf P a 0) F * eval (upperProf P a 1) G * eval (a ∘ lowerInitSub 0) G * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P))
        (c01 := eval (a ∘ lowerInitSub 0) F * eval (upperProf P a 1) F * eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) * eval (upperProf P a 0) G -
          eval (upperProf P a 0) F * eval (upperProf P a 1) G * eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 1) F)
        (c11 := eval (a ∘ lowerInitSub 0) F * eval (upperProf P a 1) F * eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) * eval (upperProf P a 0) (AllZeroHyp.A011 P) -
          eval (upperProf P a 0) F * eval (upperProf P a 1) G * eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P))
        (fun y z ↦ by linear_combination hbil y z)
      have hc01 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 1) G =
          eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 0) G := by
        have hfac : eval (upperProf P a 0) F * eval (upperProf P a 1) G * eval (a ∘ lowerInitSub 1) F *
            (eval (a ∘ lowerInitSub 0) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 1) G -
              eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 0) G) = 0 := by
          linear_combination eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) * h00 - eval (a ∘ lowerInitSub 1) G * h01
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hFU0 hGU1) hFL1))
      have hd1 : eval (upperProf P a 0) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 1) F =
          eval (upperProf P a 0) G * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P) := by
        have hfac : eval (a ∘ lowerInitSub 0) F * eval (upperProf P a 1) F * eval (a ∘ lowerInitSub 1) G *
            (eval (upperProf P a 0) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 1) F -
              eval (upperProf P a 0) G * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)) = 0 := by
          linear_combination eval (a ∘ lowerInitSub 1) F * h10 - eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P) * h00
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hFL0 hFU1) hGL1))
      exact ⟨hc01, hd1⟩
    constructor
    · let GM1 : MvPolynomial (InitialVertex 4) K :=
        (∏ m : Fin 5, lowerA4 (polyFn P) m) *
        rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
        rename (lowerInitSub 0) F * rename (lowerInitSub 1) F * rename (lowerInitSub 2) F *
        rename (lowerInitSub 0) G * rename (lowerInitSub 1) G * rename (lowerInitSub 2) G *
        clearedUpperEval P 0 F * clearedUpperEval P 0 G * clearedUpperEval P 1 F * clearedUpperEval P 1 G
      have hGM1 : GM1 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
        (rename_lowerInitSub_ne_zero 0 hb.hA0ne)) (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
        (rename_lowerInitSub_ne_zero 0 hFne)) (rename_lowerInitSub_ne_zero 1 hFne)) (rename_lowerInitSub_ne_zero 2 hFne))
        (rename_lowerInitSub_ne_zero 0 hGne)) (rename_lowerInitSub_ne_zero 1 hGne)) (rename_lowerInitSub_ne_zero 2 hGne))
        (clearedUpperEval_ne_zero hb.cand 0 hb.B110_deg hFne)) (clearedUpperEval_ne_zero hb.cand 0 hb.A001_deg hGne))
        (clearedUpperEval_ne_zero hb.cand 1 hb.B110_deg hFne)) (clearedUpperEval_ne_zero hb.cand 1 hb.A001_deg hGne)
      apply sub_eq_zero.mp; refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGM1 fun a ha ↦ ?_
      simp only [GM1, map_mul, map_prod, eval_rename, mul_ne_zero_iff] at ha
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haA', hA0_0⟩, hA0_1⟩, hFL0⟩, hFL1⟩, hFL2⟩, hGL0⟩, hGL1⟩, hGL2⟩, hclF0⟩, hclG0⟩, hclF1⟩, hclG1⟩ := ha
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp haA') m (Finset.mem_univ m)
      rw [eval_clearedUpperEval 0 hb.B110_deg a (fun k _ ↦ haA k)] at hclF0
      rw [eval_clearedUpperEval 0 hb.A001_deg a (fun k _ ↦ haA k)] at hclG0
      rw [eval_clearedUpperEval 1 hb.B110_deg a (fun k _ ↦ haA k)] at hclF1
      rw [eval_clearedUpperEval 1 hb.A001_deg a (fun k _ ↦ haA k)] at hclG1
      have h0 := (hM1_pt a haA hA0_0 hA0_1 hFL0 hFL1 hFL2 hGL0 hGL1 hGL2
        (right_ne_zero_of_mul hclF0) (right_ne_zero_of_mul hclG0)
        (right_ne_zero_of_mul hclF1) (right_ne_zero_of_mul hclG1)).1
      simp only [map_sub, map_mul, eval_rename]; exact sub_eq_zero.mpr h0
    · intro a haA hA0_0 hA0_1 hFL0 hFL1 hFL2 hGL0 hGL1 hGL2 hFU0 hGU0 hFU1 hGU1
      exact (hM1_pt a haA hA0_0 hA0_1 hFL0 hFL1 hFL2 hGL0 hGL1 hGL2 hFU0 hGU0 hFU1 hGU1).2
  -- **Step 2:** From `clearedM2_xyz_eq_zero` (linear in `x` after cancelling `-x`!), extract
  -- `[x^0]` → `c₁(L₁) = c₁(L₂)`, `d₁(L₁) = d₁(L₂)`, `G_L2 F_L1 F_U1 G_U2 = G_L1 F_L2 F_U2 G_U1`,
  -- AND `[x^1]` → exact formula for `A1_L2`!
  have hM2_pt (a : InitialData 4 K)
      (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
      (hA0_0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P) ≠ 0)
      (hA0_1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0)
      (hB1_0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.B1 P) ≠ 0)
      (hFL1 : eval (a ∘ lowerInitSub 1) F ≠ 0) (hFL2 : eval (a ∘ lowerInitSub 2) F ≠ 0)
      (hGL1 : eval (a ∘ lowerInitSub 1) G ≠ 0) (hGL2 : eval (a ∘ lowerInitSub 2) G ≠ 0)
      (hFU1 : eval (upperProf P a 1) F ≠ 0) (hGU1 : eval (upperProf P a 1) G ≠ 0)
      (hFU2 : eval (upperProf P a 2) F ≠ 0) (hGU2 : eval (upperProf P a 2) G ≠ 0) :
      (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 2) G =
        eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 1) G) ∧
      (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P) * eval (a ∘ lowerInitSub 2) F =
        eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P) * eval (a ∘ lowerInitSub 1) F) ∧
      (eval (a ∘ lowerInitSub 2) G * eval (a ∘ lowerInitSub 1) F * eval (upperProf P a 1) F * eval (upperProf P a 2) G =
        eval (a ∘ lowerInitSub 1) G * eval (a ∘ lowerInitSub 2) F * eval (upperProf P a 2) F * eval (upperProf P a 1) G) ∧
      (∀ y z : K,
        let A0L1 := y * (eval (a ∘ lowerInitSub 1) G + z * eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P))
        let B1L1 := z * (eval (a ∘ lowerInitSub 1) F + y * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P))
        let B1L2 := z * (eval (a ∘ lowerInitSub 2) F + y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P))
        let A1L2 := z * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) + y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) +
          z * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P)
        (A1L2 * eval (upperProf P a 1) F - B1L2 * eval (upperProf P a 1) (AllZeroHyp.B111 P)) *
          B1L1 * eval (upperProf P a 2) G =
        A0L1 * eval (upperProf P a 2) F * B1L2 * eval (upperProf P a 1) (AllZeroHyp.A011 P)) := by
    have hM2_lin (y z : K) :
        let A0L1 := y * (eval (a ∘ lowerInitSub 1) G + z * eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P))
        let B1L1 := z * (eval (a ∘ lowerInitSub 1) F + y * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P))
        let A0L2 := y * (eval (a ∘ lowerInitSub 2) G + z * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P))
        let B1L2 := z * (eval (a ∘ lowerInitSub 2) F + y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P))
        let A1L2 := z * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) + y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) +
          z * y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P)
        (A0L2 * eval (upperProf P a 1) F * B1L1 * eval (upperProf P a 2) G -
          A0L1 * eval (upperProf P a 2) F * B1L2 * eval (upperProf P a 1) G = 0) ∧
        ((A1L2 * eval (upperProf P a 1) F - B1L2 * eval (upperProf P a 1) (AllZeroHyp.B111 P)) *
            B1L1 * eval (upperProf P a 2) G -
          A0L1 * eval (upperProf P a 2) F * B1L2 * eval (upperProf P a 1) (AllZeroHyp.A011 P) = 0) := by
      intro A0L1 B1L1 A0L2 B1L2 A1L2
      refine lin_coeffs_eq_zero_outside _ _ Polynomial.X Polynomial.X_ne_zero fun x hx ↦ ?_
      have hx0 : x ≠ 0 := by simpa using hx
      have hM2 := clearedM2_xyz_eq_zero hb a hA0_0 hA0_1 hB1_0 haA x y z
      dsimp only at hM2; rw [hB101, hA010] at hM2; simp only [map_zero, mul_zero, zero_mul, add_zero, zero_add] at hM2
      have hfac : (-x) * ((A0L2 * eval (upperProf P a 1) F * B1L1 * eval (upperProf P a 2) G -
          A0L1 * eval (upperProf P a 2) F * B1L2 * eval (upperProf P a 1) G) +
          ((A1L2 * eval (upperProf P a 1) F - B1L2 * eval (upperProf P a 1) (AllZeroHyp.B111 P)) *
            B1L1 * eval (upperProf P a 2) G -
          A0L1 * eval (upperProf P a 2) F * B1L2 * eval (upperProf P a 1) (AllZeroHyp.A011 P)) * x) = 0 := by
        dsimp only [A0L1, B1L1, A0L2, B1L2, A1L2]; linear_combination hM2
      exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hx0)
    -- Cancel `y * z` from `(hM2_lin y z).1` via 2-var polynomial!
    have hbil0 : ∀ y z : K,
        (eval (a ∘ lowerInitSub 2) G + z * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P)) *
          (eval (a ∘ lowerInitSub 1) F + y * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P)) *
          eval (upperProf P a 1) F * eval (upperProf P a 2) G -
        (eval (a ∘ lowerInitSub 1) G + z * eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P)) *
          (eval (a ∘ lowerInitSub 2) F + y * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P)) *
          eval (upperProf P a 2) F * eval (upperProf P a 1) G = 0 := by
      let Q0 : MvPolynomial (Fin 2) K :=
        (C (eval (a ∘ lowerInitSub 2) G) + X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P))) *
          (C (eval (a ∘ lowerInitSub 1) F) + X 0 * C (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P))) *
          C (eval (upperProf P a 1) F * eval (upperProf P a 2) G) -
        (C (eval (a ∘ lowerInitSub 1) G) + X 1 * C (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P))) *
          (C (eval (a ∘ lowerInitSub 2) F) + X 0 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P))) *
          C (eval (upperProf P a 2) F * eval (upperProf P a 1) G)
      have hQ0 : Q0 = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (mul_ne_zero (X_ne_zero (0 : Fin 2)) (X_ne_zero (1 : Fin 2))) fun f hf ↦ by
          simp only [map_mul, eval_X, mul_ne_zero_iff] at hf
          have h1 := (hM2_lin (f 0) (f 1)).1
          have hfac : (f 0 * f 1) * eval f Q0 = 0 := by
            simp only [Q0, map_sub, map_mul, map_add, eval_X, eval_C]; linear_combination h1
          exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hf.1 hf.2)
      intro y z; have h0 := congrArg (MvPolynomial.eval ![y, z]) hQ0
      simp only [Q0, map_zero, map_sub, map_mul, map_add, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0
      linear_combination h0
    obtain ⟨h00, h10, h01, _⟩ := bilinear_eq_zero_coeffs
      (c00 := eval (a ∘ lowerInitSub 2) G * eval (a ∘ lowerInitSub 1) F * eval (upperProf P a 1) F * eval (upperProf P a 2) G -
        eval (a ∘ lowerInitSub 1) G * eval (a ∘ lowerInitSub 2) F * eval (upperProf P a 2) F * eval (upperProf P a 1) G)
      (c10 := eval (a ∘ lowerInitSub 2) G * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P) * eval (upperProf P a 1) F * eval (upperProf P a 2) G -
        eval (a ∘ lowerInitSub 1) G * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P) * eval (upperProf P a 2) F * eval (upperProf P a 1) G)
      (c01 := eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 1) F * eval (upperProf P a 1) F * eval (upperProf P a 2) G -
        eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 2) F * eval (upperProf P a 2) F * eval (upperProf P a 1) G)
      (c11 := eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P) * eval (upperProf P a 1) F * eval (upperProf P a 2) G -
        eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P) * eval (upperProf P a 2) F * eval (upperProf P a 1) G)
      (fun y z ↦ by linear_combination hbil0 y z)
    have hc12 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 2) G =
        eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 1) G := by
      have hfac : eval (a ∘ lowerInitSub 2) F * eval (upperProf P a 2) F * eval (upperProf P a 1) G *
          (eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 2) G -
            eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P) * eval (a ∘ lowerInitSub 1) G) = 0 := by
        linear_combination eval (a ∘ lowerInitSub 2) (AllZeroHyp.A011 P) * h00 - eval (a ∘ lowerInitSub 2) G * h01
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hFL2 hFU2) hGU1))
    have hd12 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P) * eval (a ∘ lowerInitSub 2) F =
        eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P) * eval (a ∘ lowerInitSub 1) F := by
      have hfac : eval (a ∘ lowerInitSub 2) G * eval (upperProf P a 1) F * eval (upperProf P a 2) G *
          (eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P) * eval (a ∘ lowerInitSub 2) F -
            eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P) * eval (a ∘ lowerInitSub 1) F) = 0 := by
        linear_combination eval (a ∘ lowerInitSub 2) F * h10 - eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P) * h00
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hGL2 hFU1) hGU2))
    exact ⟨hc12, hd12, sub_eq_zero.mp h00, fun y z ↦ sub_eq_zero.mp (hM2_lin y z).2⟩
  -- **Step 3:** Lift `c₁(L₁) = c₁(L₂)` to polynomial identity and extract coprime `p, q ∈ K[S₃]` (`q * A011 = p * G`)!
  have hc12_poly : rename (lowerInitSub 1) (AllZeroHyp.A011 P) * rename (lowerInitSub 2) G =
      rename (lowerInitSub 2) (AllZeroHyp.A011 P) * rename (lowerInitSub 1) G := by
    let GM2 : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, lowerA4 (polyFn P) m) *
      rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
      rename (lowerInitSub 0) (AllZeroHyp.B1 P) *
      rename (lowerInitSub 1) F * rename (lowerInitSub 2) F *
      rename (lowerInitSub 1) G * rename (lowerInitSub 2) G *
      clearedUpperEval P 1 F * clearedUpperEval P 1 G * clearedUpperEval P 2 F * clearedUpperEval P 2 G
    have hGM2 : GM2 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
      (rename_lowerInitSub_ne_zero 0 hb.hA0ne)) (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
      (rename_lowerInitSub_ne_zero 0 hB1_ne))
      (rename_lowerInitSub_ne_zero 1 hFne)) (rename_lowerInitSub_ne_zero 2 hFne))
      (rename_lowerInitSub_ne_zero 1 hGne)) (rename_lowerInitSub_ne_zero 2 hGne))
      (clearedUpperEval_ne_zero hb.cand 1 hb.B110_deg hFne)) (clearedUpperEval_ne_zero hb.cand 1 hb.A001_deg hGne))
      (clearedUpperEval_ne_zero hb.cand 2 hb.B110_deg hFne)) (clearedUpperEval_ne_zero hb.cand 2 hb.A001_deg hGne)
    apply sub_eq_zero.mp; refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGM2 fun a ha ↦ ?_
    simp only [GM2, map_mul, map_prod, eval_rename, mul_ne_zero_iff] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haA', hA0_0⟩, hA0_1⟩, hB1_0⟩, hFL1⟩, hFL2⟩, hGL1⟩, hGL2⟩, hclF1⟩, hclG1⟩, hclF2⟩, hclG2⟩ := ha
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp haA') m (Finset.mem_univ m)
    rw [eval_clearedUpperEval 1 hb.B110_deg a (fun k _ ↦ haA k)] at hclF1
    rw [eval_clearedUpperEval 1 hb.A001_deg a (fun k _ ↦ haA k)] at hclG1
    rw [eval_clearedUpperEval 2 hb.B110_deg a (fun k _ ↦ haA k)] at hclF2
    rw [eval_clearedUpperEval 2 hb.A001_deg a (fun k _ ↦ haA k)] at hclG2
    have h0 := (hM2_pt a haA hA0_0 hA0_1 hB1_0 hFL1 hFL2 hGL1 hGL2
      (right_ne_zero_of_mul hclF1) (right_ne_zero_of_mul hclG1)
      (right_ne_zero_of_mul hclF2) (right_ne_zero_of_mul hclG2)).1
    simp only [map_sub, map_mul, eval_rename]; exact sub_eq_zero.mpr h0
  obtain ⟨p, q, hpd, hqd, hqne, hpS, hqS, hq_a11, hcop⟩ :=
    exists_coprime_ratio_S3 hb.A011_deg hb.A001_deg hGne
      (vars_subset_S12_of_dead hb.A011_dead) (vars_subset_S12_of_dead hb.A001_dead)
      (hM1_out.1.trans (mul_comm _ _)) (hc12_poly.trans (mul_comm _ _))
  -- **Step 4:** Deduce `q₁ * B111 = p₁ * F` from `c₁(U₀) = d₁(L₁) = d₁(L₂)` and `U₀.(S₃) = L₂.(shiftS3 1 S₃)`!
  have hq1_b11 : rename (shiftS3 1) q * AllZeroHyp.B111 P = rename (shiftS3 1) p * F := by
    let Gd1 : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, lowerA4 (polyFn P) m) *
      rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
      rename (lowerInitSub 0) (AllZeroHyp.B1 P) *
      rename (lowerInitSub 0) F * rename (lowerInitSub 1) F * rename (lowerInitSub 2) F *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G * rename (lowerInitSub 2) G *
      clearedUpperEval P 0 F * clearedUpperEval P 0 G *
      clearedUpperEval P 1 F * clearedUpperEval P 1 G *
      clearedUpperEval P 2 F * clearedUpperEval P 2 G
    have hGd1 : Gd1 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
      (rename_lowerInitSub_ne_zero 0 hb.hA0ne)) (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
      (rename_lowerInitSub_ne_zero 0 hB1_ne))
      (rename_lowerInitSub_ne_zero 0 hFne)) (rename_lowerInitSub_ne_zero 1 hFne)) (rename_lowerInitSub_ne_zero 2 hFne))
      (rename_lowerInitSub_ne_zero 0 hGne)) (rename_lowerInitSub_ne_zero 1 hGne)) (rename_lowerInitSub_ne_zero 2 hGne))
      (clearedUpperEval_ne_zero hb.cand 0 hb.B110_deg hFne)) (clearedUpperEval_ne_zero hb.cand 0 hb.A001_deg hGne))
      (clearedUpperEval_ne_zero hb.cand 1 hb.B110_deg hFne)) (clearedUpperEval_ne_zero hb.cand 1 hb.A001_deg hGne))
      (clearedUpperEval_ne_zero hb.cand 2 hb.B110_deg hFne)) (clearedUpperEval_ne_zero hb.cand 2 hb.A001_deg hGne)
    have hL2 : rename (lowerInitSub 2) (rename (shiftS3 1) q * AllZeroHyp.B111 P - rename (shiftS3 1) p * F) = 0 :=
      CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGd1 fun a ha ↦ by
        simp only [Gd1, map_mul, map_prod, eval_rename, mul_ne_zero_iff] at ha
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haA', hA0_0⟩, hA0_1⟩, hB1_0⟩, hFL0⟩, hFL1⟩, hFL2⟩, hGL0⟩, hGL1⟩, hGL2⟩,
          hclF0⟩, hclG0⟩, hclF1⟩, hclG1⟩, hclF2⟩, hclG2⟩ := ha
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp haA') m (Finset.mem_univ m)
        rw [eval_clearedUpperEval 0 hb.B110_deg a (fun k _ ↦ haA k)] at hclF0
        rw [eval_clearedUpperEval 0 hb.A001_deg a (fun k _ ↦ haA k)] at hclG0
        rw [eval_clearedUpperEval 1 hb.B110_deg a (fun k _ ↦ haA k)] at hclF1
        rw [eval_clearedUpperEval 1 hb.A001_deg a (fun k _ ↦ haA k)] at hclG1
        rw [eval_clearedUpperEval 2 hb.B110_deg a (fun k _ ↦ haA k)] at hclF2
        rw [eval_clearedUpperEval 2 hb.A001_deg a (fun k _ ↦ haA k)] at hclG2
        have hFU0 := right_ne_zero_of_mul hclF0; have hGU0 := right_ne_zero_of_mul hclG0
        have hFU1 := right_ne_zero_of_mul hclF1; have hGU1 := right_ne_zero_of_mul hclG1
        have hFU2 := right_ne_zero_of_mul hclF2; have hGU2 := right_ne_zero_of_mul hclG2
        have hd1 := hM1_out.2 a haA hA0_0 hA0_1 hFL0 hFL1 hFL2 hGL0 hGL1 hGL2 hFU0 hGU0 hFU1 hGU1
        have hd12 := (hM2_pt a haA hA0_0 hA0_1 hB1_0 hFL1 hFL2 hGL1 hGL2 hFU1 hGU1 hFU2 hGU2).2.1
        have hqU0 := congrArg (MvPolynomial.eval (upperProf P a 0)) hq_a11
        simp only [map_mul] at hqU0
        rw [eval_rename, map_sub, map_mul, map_mul, eval_L2_shift1_eq_U0 hqS a, eval_L2_shift1_eq_U0 hpS a]
        have hfac : eval (upperProf P a 0) G * eval (a ∘ lowerInitSub 1) F *
            (eval (upperProf P a 0) q * eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P) -
              eval (upperProf P a 0) p * eval (a ∘ lowerInitSub 2) F) = 0 := by
          linear_combination eval (upperProf P a 0) q * eval (upperProf P a 0) G * (-hd12) +
            eval (upperProf P a 0) q * eval (a ∘ lowerInitSub 2) F * (-hd1) +
            eval (a ∘ lowerInitSub 1) F * eval (a ∘ lowerInitSub 2) F * hqU0
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hGU0 hFL1)
    by_contra hne
    exact rename_lowerInitSub_ne_zero 2 (sub_ne_zero.mpr hne) hL2
  -- **Step 5:** From `(hM2_pt).2.2.2` (`[x^1]` of `(M2)`), derive `A101`, `A110`, and `A111`!
  have hA1_all :
      rename (shiftS3 2) q * AllZeroHyp.A101 P = rename (shiftS3 2) p * G ∧
      rename (shiftS3 3) q * AllZeroHyp.A110 P = rename (shiftS3 3) p * F ∧
      q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q * AllZeroHyp.A111 P =
        q * rename (shiftS3 2) q * rename (shiftS3 1) p * rename (shiftS3 3) p * F +
        rename (shiftS3 1) q * rename (shiftS3 3) q * p * rename (shiftS3 2) p * G := by
    let GA1 : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, lowerA4 (polyFn P) m) *
      rename (lowerInitSub 0) (AllZeroHyp.A0 P) * rename (lowerInitSub 1) (AllZeroHyp.A0 P) *
      rename (lowerInitSub 0) (AllZeroHyp.B1 P) *
      rename (lowerInitSub 1) F * rename (lowerInitSub 2) F *
      rename (lowerInitSub 1) G * rename (lowerInitSub 2) G *
      clearedUpperEval P 1 F * clearedUpperEval P 1 G * clearedUpperEval P 2 F * clearedUpperEval P 2 G *
      rename (lowerInitSub 2) q * rename (lowerInitSub 2) (rename (shiftS3 1) q) *
      rename (lowerInitSub 2) (rename (shiftS3 2) q) * rename (lowerInitSub 2) (rename (shiftS3 3) q)
    have hGA1 : GA1 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
      (rename_lowerInitSub_ne_zero 0 hb.hA0ne)) (rename_lowerInitSub_ne_zero 1 hb.hA0ne))
      (rename_lowerInitSub_ne_zero 0 hB1_ne))
      (rename_lowerInitSub_ne_zero 1 hFne)) (rename_lowerInitSub_ne_zero 2 hFne))
      (rename_lowerInitSub_ne_zero 1 hGne)) (rename_lowerInitSub_ne_zero 2 hGne))
      (clearedUpperEval_ne_zero hb.cand 1 hb.B110_deg hFne)) (clearedUpperEval_ne_zero hb.cand 1 hb.A001_deg hGne))
      (clearedUpperEval_ne_zero hb.cand 2 hb.B110_deg hFne)) (clearedUpperEval_ne_zero hb.cand 2 hb.A001_deg hGne))
      (rename_lowerInitSub_ne_zero 2 hqne))
      (rename_lowerInitSub_ne_zero 2 (rename_shiftS3_ne_zero 1 hqS hqne)))
      (rename_lowerInitSub_ne_zero 2 (rename_shiftS3_ne_zero 2 hqS hqne)))
      (rename_lowerInitSub_ne_zero 2 (rename_shiftS3_ne_zero 3 hqS hqne))
    have hA1_pt (a : InitialData 4 K) (ha : eval a GA1 ≠ 0) :
        eval (a ∘ lowerInitSub 2) (rename (shiftS3 2) q * AllZeroHyp.A101 P - rename (shiftS3 2) p * G) = 0 ∧
        eval (a ∘ lowerInitSub 2) (rename (shiftS3 3) q * AllZeroHyp.A110 P - rename (shiftS3 3) p * F) = 0 ∧
        eval (a ∘ lowerInitSub 2) (q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q * AllZeroHyp.A111 P -
          (q * rename (shiftS3 2) q * rename (shiftS3 1) p * rename (shiftS3 3) p * F +
           rename (shiftS3 1) q * rename (shiftS3 3) q * p * rename (shiftS3 2) p * G)) = 0 := by
      simp only [GA1, map_mul, map_prod, eval_rename, mul_ne_zero_iff] at ha
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haA', hA0_0⟩, hA0_1⟩, hB1_0⟩, hFL1⟩, hFL2⟩, hGL1⟩, hGL2⟩,
        hclF1⟩, hclG1⟩, hclF2⟩, hclG2⟩, hq0L2⟩, hq1L2⟩, hq2L2⟩, hq3L2⟩ := ha
      rw [← eval_rename] at hq1L2 hq2L2 hq3L2
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp haA') m (Finset.mem_univ m)
      rw [eval_clearedUpperEval 1 hb.B110_deg a (fun k _ ↦ haA k)] at hclF1
      rw [eval_clearedUpperEval 1 hb.A001_deg a (fun k _ ↦ haA k)] at hclG1
      rw [eval_clearedUpperEval 2 hb.B110_deg a (fun k _ ↦ haA k)] at hclF2
      rw [eval_clearedUpperEval 2 hb.A001_deg a (fun k _ ↦ haA k)] at hclG2
      have hFU1 := right_ne_zero_of_mul hclF1; have hGU1 := right_ne_zero_of_mul hclG1
      have hFU2 := right_ne_zero_of_mul hclF2; have hGU2 := right_ne_zero_of_mul hclG2
      obtain ⟨_, _, hFG_cross, hM2_x1⟩ := hM2_pt a haA hA0_0 hA0_1 hB1_0 hFL1 hFL2 hGL1 hGL2 hFU1 hGU1 hFU2 hGU2
      set c1 := eval (a ∘ lowerInitSub 2) p / eval (a ∘ lowerInitSub 2) q
      set d1 := eval (a ∘ lowerInitSub 2) (rename (shiftS3 1) p) / eval (a ∘ lowerInitSub 2) (rename (shiftS3 1) q)
      set c2 := eval (a ∘ lowerInitSub 2) (rename (shiftS3 2) p) / eval (a ∘ lowerInitSub 2) (rename (shiftS3 2) q)
      set d2 := eval (a ∘ lowerInitSub 2) (rename (shiftS3 3) p) / eval (a ∘ lowerInitSub 2) (rename (shiftS3 3) q)
      have ha11_L1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A011 P) = c1 * eval (a ∘ lowerInitSub 1) G := by
        have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 1)) hq_a11
        simp only [map_mul, (eval_L012_eq_of_S3 hqS a).2, (eval_L012_eq_of_S3 hpS a).2] at h1
        dsimp only [c1]; field_simp [hq0L2]; linear_combination h1
      have hb11_L1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P) = d1 * eval (a ∘ lowerInitSub 1) F := by
        have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 1)) hq1_b11
        simp only [map_mul, eval_L1_shift1_eq_L2_shift1 hqS a, eval_L1_shift1_eq_L2_shift1 hpS a] at h1
        dsimp only [d1]; field_simp [hq1L2]; linear_combination h1
      have hb11_L2 : eval (a ∘ lowerInitSub 2) (AllZeroHyp.B111 P) = d1 * eval (a ∘ lowerInitSub 2) F := by
        have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 2)) hq1_b11
        simp only [map_mul] at h1; dsimp only [d1]; field_simp [hq1L2]; linear_combination h1
      have ha11_U1 : eval (upperProf P a 1) (AllZeroHyp.A011 P) = c2 * eval (upperProf P a 1) G := by
        have h1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hq_a11
        simp only [map_mul, ← eval_L2_shift2_eq_U1 hqS a, ← eval_L2_shift2_eq_U1 hpS a] at h1
        dsimp only [c2]; field_simp [hq2L2]; linear_combination h1
      have hb11_U1 : eval (upperProf P a 1) (AllZeroHyp.B111 P) = d2 * eval (upperProf P a 1) F := by
        have h1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hq1_b11
        simp only [map_mul, ← eval_L2_shift3_eq_U1_shift1 hqS a, ← eval_L2_shift3_eq_U1_shift1 hpS a] at h1
        dsimp only [d2]; field_simp [hq3L2]; linear_combination h1
      -- Cancel `z * (1 + d1 * y) * F_L1 * G_U2 * F_U1` from `hM2_x1` via 2-var polynomial!
      have hA1_bil : ∀ y z : K,
          z * (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) - d2 * eval (a ∘ lowerInitSub 2) F) +
          y * (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) - c2 * eval (a ∘ lowerInitSub 2) G) +
          z * y * (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P) -
            (d1 * d2 * eval (a ∘ lowerInitSub 2) F + c1 * c2 * eval (a ∘ lowerInitSub 2) G)) = 0 := by
        let QA1 : MvPolynomial (Fin 2) K :=
          X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) - d2 * eval (a ∘ lowerInitSub 2) F) +
          X 0 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) - c2 * eval (a ∘ lowerInitSub 2) G) +
          X 1 * X 0 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P) -
            (d1 * d2 * eval (a ∘ lowerInitSub 2) F + c1 * c2 * eval (a ∘ lowerInitSub 2) G))
        let G2 : MvPolynomial (Fin 2) K := X 1 * (1 + C d1 * X 0)
        have hG2_ne : G2 ≠ 0 := mul_ne_zero (X_ne_zero 1) (fun h0 ↦ by
          have := congrArg (MvPolynomial.eval (fun _ ↦ 0)) h0; simp at this)
        have hQA1 : QA1 = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG2_ne fun f hf ↦ by
          simp only [G2, map_mul, map_add, map_one, eval_X, eval_C, mul_ne_zero_iff] at hf
          have hx1 := hM2_x1 (f 0) (f 1)
          dsimp only at hx1; rw [ha11_L1, hb11_L1, hb11_L2, ha11_U1, hb11_U1] at hx1
          have hfac : (f 1 * (1 + d1 * f 0) * eval (a ∘ lowerInitSub 1) F * eval (upperProf P a 2) G *
              eval (upperProf P a 1) F) * eval f QA1 = 0 := by
            simp only [QA1, map_add, map_mul, eval_X, eval_C]
            linear_combination hx1 - f 0 * f 1 * (1 + d1 * f 0) * (1 + c1 * f 1) * c2 * hFG_cross
          exact (mul_eq_zero.mp hfac).resolve_left
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf.1 hf.2) hFL1) hGU2) hFU1)
        intro y z; have h0 := congrArg (MvPolynomial.eval ![y, z]) hQA1
        simpa only [QA1, map_zero, map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one] using h0
      obtain ⟨_, h10, h01, h11⟩ := bilinear_eq_zero_coeffs
        (c00 := 0)
        (c10 := eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) - c2 * eval (a ∘ lowerInitSub 2) G)
        (c01 := eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P) - d2 * eval (a ∘ lowerInitSub 2) F)
        (c11 := eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P) -
          (d1 * d2 * eval (a ∘ lowerInitSub 2) F + c1 * c2 * eval (a ∘ lowerInitSub 2) G))
        (fun y z ↦ by linear_combination hA1_bil y z)
      refine ⟨?_, ?_, ?_⟩
      · simp only [map_sub, map_mul]; dsimp only [c2] at h10; field_simp [hq2L2] at h10; linear_combination h10
      · simp only [map_sub, map_mul]; dsimp only [d2] at h01; field_simp [hq3L2] at h01; linear_combination h01
      · simp only [map_sub, map_add, map_mul]
        dsimp only [c1, d1, c2, d2] at h11; field_simp [hq0L2, hq1L2, hq2L2, hq3L2] at h11; linear_combination h11
    have hlift {R : MvPolynomial NonTop4 K} (hR : ∀ a, eval a GA1 ≠ 0 → eval (a ∘ lowerInitSub 2) R = 0) : R = 0 := by
      have h0 : rename (lowerInitSub 2) R = 0 :=
        CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGA1 fun a ha ↦ by rw [eval_rename]; exact hR a ha
      by_contra hne; exact rename_lowerInitSub_ne_zero 2 hne h0
    exact ⟨sub_eq_zero.mp (hlift fun a ha ↦ (hA1_pt a ha).1),
      sub_eq_zero.mp (hlift fun a ha ↦ (hA1_pt a ha).2.1),
      sub_eq_zero.mp (hlift fun a ha ↦ (hA1_pt a ha).2.2)⟩
  exact ⟨p, q, hpd, hqd, hqne, hpS, hqS, hcop, hq_a11, hq1_b11, hA1_all.1, hA1_all.2.1, hA1_all.2.2⟩

/-- Helper: `(mB-e01-4)` expansion in `e01V → 0` for `r ∈ {3, 4}` (§7.2.2)! -/
private theorem step4_mB_e01_4 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hB101 : B101 P = 0) (hA010 : A010 P = 0)
    {p q : MvPolynomial NonTop4 K} (hpS : p.vars ⊆ S3) (hqS : q.vars ⊆ S3)
    (hq_a11 : q * AllZeroHyp.A011 P = p * A001 P)
    (hq1_b11 : rename (shiftS3 1) q * AllZeroHyp.B111 P = rename (shiftS3 1) p * B110 P)
    (hq2_A101 : rename (shiftS3 2) q * AllZeroHyp.A101 P = rename (shiftS3 2) p * A001 P)
    (hq3_A110 : rename (shiftS3 3) q * AllZeroHyp.A110 P = rename (shiftS3 3) p * B110 P)
    (hq_A111 : q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q * AllZeroHyp.A111 P =
      q * rename (shiftS3 2) q * rename (shiftS3 1) p * rename (shiftS3 3) p * B110 P +
      rename (shiftS3 1) q * rename (shiftS3 3) q * p * rename (shiftS3 2) p * A001 P)
    (r : Fin 5) (hr : r = 3 ∨ r = 4) (a : InitialData 4 K)
    (hA234 : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval a (lowerA4 (polyFn P) m) ≠ 0)
    (hA0_0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P) ≠ 0)
    (hA0_1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) ≠ 0)
    (hB1_0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.B1 P) ≠ 0)
    (hB1_1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) ≠ 0)
    (hF2 : eval (upperProf P a 2) (B110 P) ≠ 0)
    (hG2 : eval (upperProf P a 2) (A001 P) ≠ 0)
    (hGr : eval (upperProf P a r) (A001 P) ≠ 0)
    (hq_U2 : ∀ k : Fin 4, eval (upperProf P a 2) (rename (shiftS3 k) q) ≠ 0)
    (hq_Ur : ∀ k : Fin 4, eval (upperProf P a r) (rename (shiftS3 k) q) ≠ 0) :
    let F := B110 P; let G := A001 P
    let c0 := eval (a ∘ lowerInitSub 0) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P)
    let c1 := eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P)
    let gU : Fin 5 → Fin 4 → K := fun s k ↦
      eval (upperProf P a s) (rename (shiftS3 k) p) / eval (upperProf P a s) (rename (shiftS3 k) q)
    eval (upperProf P a 2) G * c1 * (gU 2 0 - gU r 0) +
      eval (upperProf P a 2) G * c1 ^ 2 * (gU 2 1 - gU r 1) -
      eval (upperProf P a 2) G * c0 * c1 * (gU 2 2 - gU r 2) +
      eval (upperProf P a 2) F * c0 * (gU 2 3 - gU r 3) = 0 := by
  intro F G c0 c1 gU
  have hMA := hb.cand.multiAffine
  let r0 := eval (a ∘ lowerInitSub 0) (AllZeroHyp.A1 P) / eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P)
  let r1 := eval (a ∘ lowerInitSub 1) (AllZeroHyp.A1 P) / eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P)
  have hc0_ne : c0 ≠ 0 := div_ne_zero hB1_0 hA0_0
  have hc1_ne : c1 ≠ 0 := div_ne_zero hB1_1 hA0_1
  have hAB_fac (u : NonTop4 → K) (huq : ∀ k : Fin 4, eval u (rename (shiftS3 k) q) ≠ 0) :
      let gk : Fin 4 → K := fun k ↦ eval u (rename (shiftS3 k) p) / eval u (rename (shiftS3 k) q)
      eval u (topBSub P) = u (w3Sub 0) * u w23SubB * (1 + gk 1 * u (w3Sub 1)) * eval u F ∧
      eval u (topASub P) = u (w3Sub 1) * (1 + gk 0 * u w23SubB) * (1 + gk 2 * u (w3Sub 0)) * eval u G +
        gk 3 * (u (w3Sub 0) * u w23SubB * (1 + gk 1 * u (w3Sub 1)) * eval u F) := by
    intro gk
    have hq0 : eval u q ≠ 0 := by have h0 := huq 0; rw [rename_shiftS3_zero] at h0; exact h0
    have hq1 := huq 1; have hq2 := huq 2; have hq3 := huq 3
    have ha11_u : eval u (AllZeroHyp.A011 P) = gk 0 * eval u G := by
      have h1 := congrArg (MvPolynomial.eval u) hq_a11; simp only [map_mul] at h1
      dsimp only [gk]; rw [rename_shiftS3_zero, rename_shiftS3_zero]; field_simp [hq0]; linear_combination h1
    have hb11_u : eval u (AllZeroHyp.B111 P) = gk 1 * eval u F := by
      have h1 := congrArg (MvPolynomial.eval u) hq1_b11; simp only [map_mul] at h1
      dsimp only [gk]; field_simp [hq1]; linear_combination h1
    have h101_u : eval u (AllZeroHyp.A101 P) = gk 2 * eval u G := by
      have h1 := congrArg (MvPolynomial.eval u) hq2_A101; simp only [map_mul] at h1
      dsimp only [gk]; field_simp [hq2]; linear_combination h1
    have h110_u : eval u (AllZeroHyp.A110 P) = gk 3 * eval u F := by
      have h1 := congrArg (MvPolynomial.eval u) hq3_A110; simp only [map_mul] at h1
      dsimp only [gk]; field_simp [hq3]; linear_combination h1
    have h111_u : eval u (AllZeroHyp.A111 P) = gk 1 * gk 3 * eval u F + gk 0 * gk 2 * eval u G := by
      have h1 := congrArg (MvPolynomial.eval u) hq_A111; simp only [map_add, map_mul] at h1
      dsimp only [gk] at h1 ⊢; rw [rename_shiftS3_zero, rename_shiftS3_zero]
      field_simp [hq0, hq1, hq2, hq3] at h1 ⊢; linear_combination h1
    constructor
    · rw [hb.B_eq, hb.B1_decomp, hB101]; simp only [map_add, map_mul, map_zero, eval_X, mul_zero, add_zero, hb11_u]; ring
    · rw [hb.A_eq, hb.A0_decomp, hb.A1_decomp, hA010]
      simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, ha11_u, h101_u, h110_u, h111_u]; ring
  have hU_S12_e01 (s : Fin 5) (hs : s = 2 ∨ s = 3 ∨ s = 4) (t : K)
      {Q : MvPolynomial NonTop4 K} (hQS : Q.vars ⊆ S12) :
      eval (upperProf P (update a e01V t) s) Q = eval (upperProf P a s) Q := by
    refine eval_congr_vars fun v hv ↦ ?_
    have hvS := hQS hv
    have hne : v ≠ w3Sub 0 ∧ v ≠ w3Sub 1 ∧ v ≠ w23SubB := by
      simp only [S12, Finset.mem_erase] at hvS; exact ⟨hvS.2.2.1, hvS.2.1, hvS.1⟩
    refine upperProf_update_of_avoid hMA (fun hw h' ↦ ?_) (fun hw ↦ ?_) a t
    · have hs' : Fin.insertNth (α := fun _ ↦ Bool) s true v.1 = Fin.insertNth (α := fun _ ↦ Bool) s true w23SubB.1 := by
        have hval := congrArg Subtype.val h'
        rcases hs with rfl | rfl | rfl <;> exact hval.trans (by decide)
      exact hne.2.2 (Subtype.ext (insertNth_bool_injective s true hs'))
    · obtain ⟨heq_up, _⟩ := eq_upSlot_of_not_lt s v hw
      have hne01 : missCoord (Fin.insertNth s true v.1) ≠ 0 ∧ missCoord (Fin.insertNth s true v.1) ≠ 1 := by
        rcases hs with rfl | rfl | rfl <;>
          exact ⟨fun h0 ↦ hne.1 (heq_up.trans (by rw [h0]; decide)),
                 fun h1 ↦ hne.2.1 (heq_up.trans (by rw [h1]; decide))⟩
      generalize missCoord (Fin.insertNth s true v.1) = k at hne01 ⊢
      rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) k with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne01.1
      · exact absurd rfl hne01.2
      · decide
      · decide
      · decide
  let D0p : Polynomial K := 1 + Polynomial.C r0 * Polynomial.X
  let D1p : Polynomial K := 1 + Polynomial.C r1 * Polynomial.X
  let Z0n : Polynomial K := Polynomial.C (-c0) * Polynomial.X
  let Z1n : Polynomial K := Polynomial.C (-c1) * Polynomial.X
  let B2p : Polynomial K := (D1p + Polynomial.C (gU 2 1) * Z1n) * Polynomial.C (eval (upperProf P a 2) F)
  let Brp : Polynomial K := (D1p + Polynomial.C (gU r 1) * Z1n) * Polynomial.C (eval (upperProf P a r) F)
  let A2p : Polynomial K :=
    Polynomial.C (-c1) * (1 + Polynomial.C (gU 2 0) * Polynomial.X) * (D0p + Polynomial.C (gU 2 2) * Z0n) *
      Polynomial.C (eval (upperProf P a 2) G) +
    Polynomial.C (-c0 * gU 2 3) * Polynomial.X * B2p
  let Arp : Polynomial K :=
    Polynomial.C (-c1) * (1 + Polynomial.C (gU r 0) * Polynomial.X) * (D0p + Polynomial.C (gU r 2) * Z0n) *
      Polynomial.C (eval (upperProf P a r) G) +
    Polynomial.C (-c0 * gU r 3) * Polynomial.X * Brp
  let Pt : Polynomial K := B2p * Arp - Brp * A2p
  have hD0_ne : D0p ≠ 0 := fun h0 ↦ by have := congrArg (fun p : Polynomial K ↦ p.eval 0) h0; simp [D0p] at this
  have hD1_ne : D1p ≠ 0 := fun h0 ↦ by have := congrArg (fun p : Polynomial K ↦ p.eval 0) h0; simp [D1p] at this
  have hPt_zero : Pt = 0 := poly_eq_zero_of_eval_zero_outside Pt (Polynomial.X * D0p * D1p)
      (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hD0_ne) hD1_ne) fun t ht ↦ by
    simp only [Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at ht
    obtain ⟨⟨ht0, hd0⟩, hd1⟩ := ht
    have hd0' : 1 + r0 * t ≠ 0 := by simpa [D0p] using hd0
    have hd1' : 1 + r1 * t ≠ 0 := by simpa [D1p] using hd1
    set at_ := update a e01V t
    have hL0_at : at_ ∘ lowerInitSub 0 = update (a ∘ lowerInitSub 0) (w3Sub 0) t :=
      comp_update_lowerInitSub_eq 0 e01V (w3Sub 0) (by decide) a t
    have hL1_at : at_ ∘ lowerInitSub 1 = update (a ∘ lowerInitSub 1) (w3Sub 0) t :=
      comp_update_lowerInitSub_eq 1 e01V (w3Sub 0) (by decide) a t
    have hA0_val : eval at_ (lowerA4 (polyFn P) 0) = eval (a ∘ lowerInitSub 0) (AllZeroHyp.A0 P) * (1 + r0 * t) := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL0_at, eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 0))]
      dsimp only [r0]; field_simp [hA0_0]
    have hA1_val : eval at_ (lowerA4 (polyFn P) 1) = eval (a ∘ lowerInitSub 1) (AllZeroHyp.A0 P) * (1 + r1 * t) := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL1_at, eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 0))]
      dsimp only [r1]; field_simp [hA0_1]
    have hB0_val : eval at_ (lowerB4 (polyFn P) 0) = t * eval (a ∘ lowerInitSub 0) (AllZeroHyp.B1 P) := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hL0_at, eval_update_linear (degreeOf_topBSub_le_one hMA (w3Sub 0))]
      change eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 0) (topBSub P)) + _ = _
      rw [hb.hB0, map_zero, zero_add]
    have hB1_val : eval at_ (lowerB4 (polyFn P) 1) = t * eval (a ∘ lowerInitSub 1) (AllZeroHyp.B1 P) := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hL1_at, eval_update_linear (degreeOf_topBSub_le_one hMA (w3Sub 0))]
      change eval (a ∘ lowerInitSub 1) (evalZeroVar (w3Sub 0) (topBSub P)) + _ = _
      rw [hb.hB0, map_zero, zero_add]
    have hZ0_val : lowerZ P id at_ 0 = (-c0 * t) / (1 + r0 * t) := by
      unfold lowerZ; simp only [Function.comp_id, hA0_val, hB0_val]; dsimp only [c0]; field_simp [hA0_0, hd0']
    have hZ1_val : lowerZ P id at_ 1 = (-c1 * t) / (1 + r1 * t) := by
      unfold lowerZ; simp only [Function.comp_id, hA1_val, hB1_val]; dsimp only [c1]; field_simp [hA0_1, hd1']
    have hatA : ∀ m : Fin 5, eval at_ (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
      · rw [hA0_val]; exact mul_ne_zero hA0_0 hd0'
      · rw [hA1_val]; exact mul_ne_zero hA0_1 hd1'
      · dsimp only [at_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 2 (by decide : e01V.1 2 = true),
          ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact hA234 2 (by decide) (by decide)
      · dsimp only [at_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 3 (by decide : e01V.1 3 = true),
          ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact hA234 3 (by decide) (by decide)
      · dsimp only [at_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e01V.1 4 = true),
          ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact hA234 4 (by decide) (by decide)
    have hshS12 (k : Fin 4) {Q : MvPolynomial NonTop4 K} (hQS : Q.vars ⊆ S3) : (rename (shiftS3 k) Q).vars ⊆ S12 :=
      fun v hv ↦ by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename (shiftS3 k) Q hv)
        have hwS := hQS hw; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hwS
        fin_cases k <;> rcases hwS with rfl | rfl | rfl <;> decide
    have hcr := cross_upperProf hb.cand at_ 2 r hatA
    have hfac2 := hAB_fac (upperProf P at_ 2) (fun k ↦ by
      rw [hU_S12_e01 2 (Or.inl rfl) t (hshS12 k hqS)]; exact hq_U2 k)
    have hfacr := hAB_fac (upperProf P at_ r) (fun k ↦ by
      rw [hU_S12_e01 r (Or.inr hr) t (hshS12 k hqS)]; exact hq_Ur k)
    dsimp only at hfac2 hfacr
    have hslots (s : Fin 5) (hs : s = 2 ∨ s = 3 ∨ s = 4) :
        upperProf P at_ s (w3Sub 0) = (-c0 * t) / (1 + r0 * t) ∧
        upperProf P at_ s (w3Sub 1) = (-c1 * t) / (1 + r1 * t) ∧
        upperProf P at_ s w23SubB = t := by
      have h0 : upSlot s 0 = w3Sub 0 := by rcases hs with rfl | rfl | rfl <;> decide
      have h1 : upSlot s 1 = w3Sub 1 := by rcases hs with rfl | rfl | rfl <;> decide
      have hne0 : (0 : Fin 5) ≠ s := by rcases hs with rfl | rfl | rfl <;> decide
      have hne1 : (1 : Fin 5) ≠ s := by rcases hs with rfl | rfl | rfl <;> decide
      have hlt : Cube.weight (Fin.insertNth s true w23SubB.1) < 4 := by rcases hs with rfl | rfl | rfl <;> decide
      have heq : (⟨Fin.insertNth s true w23SubB.1, hlt⟩ : InitialVertex 4) = e01V :=
        Subtype.ext (show Fin.insertNth s true w23SubB.1 = e01V.1 by rcases hs with rfl | rfl | rfl <;> decide)
      refine ⟨?_, ?_, ?_⟩
      · rw [← h0, upperProf_upSlot P at_ hne0, hZ0_val]
      · rw [← h1, upperProf_upSlot P at_ hne1, hZ1_val]
      · rw [upperProf_eq_of_lt_eq P at_ s w23SubB e01V hlt heq]; simp [at_]
    have hs2 := hslots 2 (Or.inl rfl); have hsr := hslots r (Or.inr hr)
    have hg_eq (s : Fin 5) (hs : s = 2 ∨ s = 3 ∨ s = 4) (k : Fin 4) :
        eval (upperProf P at_ s) (rename (shiftS3 k) p) / eval (upperProf P at_ s) (rename (shiftS3 k) q) = gU s k := by
      dsimp only [gU]
      rw [hU_S12_e01 s hs t (hshS12 k hpS), hU_S12_e01 s hs t (hshS12 k hqS)]
    rw [hfac2.1, hfac2.2, hfacr.1, hfacr.2, hs2.1, hs2.2.1, hs2.2.2, hsr.1, hsr.2.1, hsr.2.2,
      hU_S12_e01 2 (Or.inl rfl) t (vars_subset_S12_of_dead hb.B110_dead),
      hU_S12_e01 2 (Or.inl rfl) t (vars_subset_S12_of_dead hb.A001_dead),
      hU_S12_e01 r (Or.inr hr) t (vars_subset_S12_of_dead hb.B110_dead),
      hU_S12_e01 r (Or.inr hr) t (vars_subset_S12_of_dead hb.A001_dead),
      hg_eq 2 (Or.inl rfl) 0, hg_eq 2 (Or.inl rfl) 1, hg_eq 2 (Or.inl rfl) 2, hg_eq 2 (Or.inl rfl) 3,
      hg_eq r (Or.inr hr) 0, hg_eq r (Or.inr hr) 1, hg_eq r (Or.inr hr) 2, hg_eq r (Or.inr hr) 3] at hcr
    have hmul : (-c0 * t ^ 3) * Pt.eval t = 0 := by
      simp only [Pt, B2p, Brp, A2p, Arp, D0p, D1p, Z0n, Z1n, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
      exact field_clear_mB_e01 t c0 c1 r0 r1 _ _ _ _ (gU 2 0) (gU 2 1) (gU 2 2) (gU 2 3)
        (gU r 0) (gU r 1) (gU r 2) (gU r 3) hd0' hd1' hcr
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (neg_ne_zero.mpr hc0_ne) (pow_ne_zero 3 ht0))
  -- `[X^0]` gives `F₂ G_r = F_r G₂`; `[X^1]` cancels `F₂ G_r` and yields `(mB-e01-4)`!
  have hc0_eq : eval (upperProf P a 2) F * eval (upperProf P a r) G =
      eval (upperProf P a r) F * eval (upperProf P a 2) G := by
    have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hPt_zero
    simp only [Pt, B2p, Brp, A2p, Arp, D0p, D1p, Z0n, Z1n, Polynomial.eval_zero, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, add_zero, one_mul, mul_one] at h0
    have hfac : (-c1) * (eval (upperProf P a 2) F * eval (upperProf P a r) G -
        eval (upperProf P a r) F * eval (upperProf P a 2) G) = 0 := by linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hc1_ne))
  have hc1_eq : Pt.coeff 1 = 0 := by rw [hPt_zero, Polynomial.coeff_zero]
  have hPt_c1 : Pt.coeff 1 =
      eval (upperProf P a 2) F * eval (upperProf P a r) G *
        ((-c1) * (r0 + r1 + gU r 0 - c1 * gU 2 1 - c0 * gU r 2)) -
      eval (upperProf P a r) F * eval (upperProf P a 2) G *
        ((-c1) * (r0 + r1 + gU 2 0 - c1 * gU r 1 - c0 * gU 2 2)) +
      eval (upperProf P a 2) F * eval (upperProf P a r) F * c0 * (gU 2 3 - gU r 3) := by
    simp only [Pt, B2p, Brp, A2p, Arp, D0p, D1p, Z0n, Z1n, Polynomial.coeff_sub, Polynomial.coeff_add,
      coeff_one_mul, coeff_zero_mul, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one,
      show (1 : ℕ) ≠ 0 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
    ring
  rw [hPt_c1] at hc1_eq
  have hfac : eval (upperProf P a 2) F * eval (upperProf P a r) G *
      (eval (upperProf P a 2) G * c1 * (gU 2 0 - gU r 0) +
        eval (upperProf P a 2) G * c1 ^ 2 * (gU 2 1 - gU r 1) -
        eval (upperProf P a 2) G * c0 * c1 * (gU 2 2 - gU r 2) +
        eval (upperProf P a 2) F * c0 * (gU 2 3 - gU r 3)) = 0 := by
    linear_combination eval (upperProf P a 2) G * hc1_eq +
      (eval (upperProf P a 2) G * (c1 * (r0 + r1 + gU 2 0 - c1 * gU r 1 - c0 * gU 2 2)) +
        eval (upperProf P a 2) F * c0 * (gU 2 3 - gU r 3)) * hc0_eq
  exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hF2 hGr)

set_option maxHeartbeats 800000 in
/-- **Step 4, Case `mB` Pole Exclusion (`§7.2.2`):** `u₃ ∤ q(b, u₂, u₃)` (`evalZeroVar (w1Sub 3) q ≠ 0`). -/
private theorem step4_mB_q0_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hB101 : B101 P = 0) (hA010 : A010 P = 0) (hFne : B110 P ≠ 0) (hGne : A001 P ≠ 0)
    {p q : MvPolynomial NonTop4 K} (hpd : ∀ v, p.degreeOf v ≤ 1) (hqd : ∀ v, q.degreeOf v ≤ 1)
    (hqne : q ≠ 0) (hpS : p.vars ⊆ S3) (hqS : q.vars ⊆ S3) (hcop : ∀ d : MvPolynomial NonTop4 K, d ∣ p → d ∣ q → IsUnit d)
    (hq_a11 : q * AllZeroHyp.A011 P = p * A001 P)
    (hq1_b11 : rename (shiftS3 1) q * AllZeroHyp.B111 P = rename (shiftS3 1) p * B110 P)
    (hq2_A101 : rename (shiftS3 2) q * AllZeroHyp.A101 P = rename (shiftS3 2) p * A001 P)
    (hq3_A110 : rename (shiftS3 3) q * AllZeroHyp.A110 P = rename (shiftS3 3) p * B110 P)
    (hq_A111 : q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q * AllZeroHyp.A111 P =
      q * rename (shiftS3 2) q * rename (shiftS3 1) p * rename (shiftS3 3) p * B110 P +
      rename (shiftS3 1) q * rename (shiftS3 3) q * p * rename (shiftS3 2) p * A001 P) :
    evalZeroVar (w1Sub 3) q ≠ 0 := by
  intro hq0_eq
  have hMA := hb.cand.multiAffine
  set F := B110 P; set G := A001 P
  set q1 := pderiv (w1Sub 3) q
  set p0 := evalZeroVar (w1Sub 3) p
  set p1 := pderiv (w1Sub 3) p
  have hq_eq : q = X (w1Sub 3) * q1 := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hqd (w1Sub 3)) hq0_eq
  have hp_eq : p = p0 + X (w1Sub 3) * p1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hpd (w1Sub 3)); linear_combination h1
  have hq1_ne : q1 ≠ 0 := fun h0 ↦ hqne (by rw [hq_eq, h0, mul_zero])
  have hp0_ne : p0 ≠ 0 := fun h0 ↦ by
    have hp_div : X (w1Sub 3) ∣ p := ⟨p1, by rw [hp_eq, h0, zero_add]⟩
    have hq_div : X (w1Sub 3) ∣ q := ⟨q1, hq_eq⟩
    have hu : IsUnit (X (w1Sub 3) : MvPolynomial NonTop4 K) := hcop (X (w1Sub 3)) hp_div hq_div
    obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have := congrArg (pderiv (w1Sub 3)) hc; simp [pderiv_X_self, pderiv_C] at this
  have hq1_deg : ∀ v, q1.degreeOf v ≤ 1 := deg_le_one_pd hqd _
  have hp0_deg : ∀ v, p0.degreeOf v ≤ 1 := deg_le_one_ez hpd _
  have hq1S : q1.vars ⊆ S3 := fun v hv ↦ hqS (vars_pderiv_sub _ _ hv)
  have hp0S : p0.vars ⊆ S3 := fun v hv ↦ hpS (by by_contra hn; exact notMem_vars_ez_of_notMem _ _ _ hn hv)
  have hp1S : p1.vars ⊆ S3 := fun v hv ↦ hpS (vars_pderiv_sub _ _ hv)
  have hq1_no3 : w1Sub 3 ∉ q1.vars := notMem_vars_pderiv_of_degreeOf_le_one (hqd (w1Sub 3))
  have hp0_no3 : w1Sub 3 ∉ p0.vars := notMem_vars_evalZeroVar _ _
  have hp1_no3 : w1Sub 3 ∉ p1.vars := notMem_vars_pderiv_of_degreeOf_le_one (hpd (w1Sub 3))
  have hshS12 (k : Fin 4) {R : MvPolynomial NonTop4 K} (hRS : R.vars ⊆ S3) : (rename (shiftS3 k) R).vars ⊆ S12 :=
    fun v hv ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename (shiftS3 k) R hv)
      have hwS := hRS hw; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hwS
      fin_cases k <;> rcases hwS with rfl | rfl | rfl <;> decide
  have hsh_no3 (k : Fin 4) {R : MvPolynomial NonTop4 K} (hRS : R.vars ⊆ S3) (hR3 : w1Sub 3 ∉ R.vars) :
      w03SubB ∉ (rename (shiftS3 k) R).vars ∧ w13SubB ∉ (rename (shiftS3 k) R).vars ∧ w3Sub 2 ∉ (rename (shiftS3 k) R).vars := by
    have hmem (u : NonTop4) (hu : u = w03SubB ∨ u = w13SubB ∨ u = w3Sub 2) : u ∉ (rename (shiftS3 k) R).vars := fun hm ↦ by
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename (shiftS3 k) R hm)
      have hwS := hRS hw; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hwS
      rcases hwS with rfl | rfl | rfl
      · fin_cases k <;> rcases hu with rfl | rfl | rfl <;> exact absurd heq (by decide)
      · fin_cases k <;> rcases hu with rfl | rfl | rfl <;> exact absurd heq (by decide)
      · exact hR3 hw
    exact ⟨hmem _ (Or.inl rfl), hmem _ (Or.inr (Or.inl rfl)), hmem _ (Or.inr (Or.inr rfl))⟩
  have hsh0_no (R : MvPolynomial NonTop4 K) (hRS : R.vars ⊆ S3) :
      w03SubB ∉ (rename (shiftS3 0) R).vars ∧ w13SubB ∉ (rename (shiftS3 0) R).vars ∧ w3Sub 2 ∉ (rename (shiftS3 0) R).vars := by
    have hmem (u : NonTop4) (hu : u = w03SubB ∨ u = w13SubB ∨ u = w3Sub 2) : u ∉ (rename (shiftS3 0) R).vars := fun hm ↦ by
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename (shiftS3 0) R hm)
      have hwS := hRS hw; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hwS
      rcases hwS with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> exact absurd heq (by decide)
    exact ⟨hmem _ (Or.inl rfl), hmem _ (Or.inr (Or.inl rfl)), hmem _ (Or.inr (Or.inr rfl))⟩
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  have hGA_ne : rename (lowerInitSub 0) G + X w0V * rename (lowerInitSub 0) (AllZeroHyp.A011 P) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (evalZeroVar w0V) h0
    dsimp only [G] at h1
    simp only [map_zero, map_add, map_mul, evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 0 w23SubB = w0V) hb.A001_dead.2.2] at h1
    exact rename_lowerInitSub_ne_zero 0 hGne h1
  let G_open : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, lowerA4 (polyFn P) m) * X w0V *
    rename (lowerInitSub 0) F * rename (lowerInitSub 1) F * rename (lowerInitSub 2) F *
    rename (lowerInitSub 0) G * rename (lowerInitSub 1) G * rename (lowerInitSub 2) G *
    (rename (lowerInitSub 0) G + X w0V * rename (lowerInitSub 0) (AllZeroHyp.A011 P)) *
    rename (lowerInitSub 0) q * rename (lowerInitSub 0) (rename (shiftS3 1) q) *
    rename (lowerInitSub 1) (rename (shiftS3 1) q) *
    clearedUpperEval P 2 F * clearedUpperEval P 2 G * clearedUpperEval P 3 G *
    (∏ k : Fin 4, clearedUpperEval P 2 (rename (shiftS3 k) q)) *
    clearedUpperEval P 3 q *
    clearedUpperEval P 3 (rename (shiftS3 1) q1) *
    clearedUpperEval P 3 (rename (shiftS3 2) q1) *
    clearedUpperEval P 3 (rename (shiftS3 2) p0) *
    clearedUpperEval P 3 (rename (shiftS3 3) q1)
  have hG_open_ne : G_open ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (X_ne_zero _))
    (rename_lowerInitSub_ne_zero 0 hFne)) (rename_lowerInitSub_ne_zero 1 hFne)) (rename_lowerInitSub_ne_zero 2 hFne))
    (rename_lowerInitSub_ne_zero 0 hGne)) (rename_lowerInitSub_ne_zero 1 hGne)) (rename_lowerInitSub_ne_zero 2 hGne))
    hGA_ne)
    (rename_lowerInitSub_ne_zero 0 hqne))
    (rename_lowerInitSub_ne_zero 0 (rename_shiftS3_ne_zero 1 hqS hqne)))
    (rename_lowerInitSub_ne_zero 1 (rename_shiftS3_ne_zero 1 hqS hqne)))
    (clearedUpperEval_ne_zero hb.cand 2 hb.B110_deg hFne)) (clearedUpperEval_ne_zero hb.cand 2 hb.A001_deg hGne))
    (clearedUpperEval_ne_zero hb.cand 3 hb.A001_deg hGne))
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ clearedUpperEval_ne_zero hb.cand 2 (deg_le_one_rename_shiftS3 k hqd hqS) (rename_shiftS3_ne_zero k hqS hqne)))
    (clearedUpperEval_ne_zero hb.cand 3 hqd hqne))
    (clearedUpperEval_ne_zero hb.cand 3 (deg_le_one_rename_shiftS3 1 hq1_deg hq1S) (rename_shiftS3_ne_zero 1 hq1S hq1_ne)))
    (clearedUpperEval_ne_zero hb.cand 3 (deg_le_one_rename_shiftS3 2 hq1_deg hq1S) (rename_shiftS3_ne_zero 2 hq1S hq1_ne)))
    (clearedUpperEval_ne_zero hb.cand 3 (deg_le_one_rename_shiftS3 2 hp0_deg hp0S) (rename_shiftS3_ne_zero 2 hp0S hp0_ne)))
    (clearedUpperEval_ne_zero hb.cand 3 (deg_le_one_rename_shiftS3 3 hq1_deg hq1S) (rename_shiftS3_ne_zero 3 hq1S hq1_ne))
  obtain ⟨a, ha⟩ : ∃ a : InitialData 4 K, eval a G_open ≠ 0 := by
    by_contra hall; push Not at hall
    exact hG_open_ne (MvPolynomial.funext fun a ↦ by rw [map_zero]; exact hall a)
  simp only [G_open, map_mul, map_add, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haA', hw0⟩, hFL0⟩, hFL1⟩, hFL2⟩, hGL0⟩, hGL1⟩, hGL2⟩, hGA0⟩,
    hq0L0⟩, hq1L0⟩, hq1L1⟩, hclF2⟩, hclG2⟩, hclG3⟩, hclqU2⟩, hclq0U3⟩, hclq1U3⟩, hclq2U3⟩, hclp2U3⟩, hclq3U3⟩ := ha
  rw [← eval_rename] at hq1L0 hq1L1
  have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp haA') m (Finset.mem_univ m)
  rw [eval_clearedUpperEval 2 hb.B110_deg a (fun k _ ↦ haA k)] at hclF2
  rw [eval_clearedUpperEval 2 hb.A001_deg a (fun k _ ↦ haA k)] at hclG2
  rw [eval_clearedUpperEval 3 hqd a (fun k _ ↦ haA k)] at hclq0U3
  rw [eval_clearedUpperEval 3 (deg_le_one_rename_shiftS3 1 hq1_deg hq1S) a (fun k _ ↦ haA k)] at hclq1U3
  rw [eval_clearedUpperEval 3 (deg_le_one_rename_shiftS3 2 hq1_deg hq1S) a (fun k _ ↦ haA k)] at hclq2U3
  rw [eval_clearedUpperEval 3 (deg_le_one_rename_shiftS3 2 hp0_deg hp0S) a (fun k _ ↦ haA k)] at hclp2U3
  rw [eval_clearedUpperEval 3 (deg_le_one_rename_shiftS3 3 hq1_deg hq1S) a (fun k _ ↦ haA k)] at hclq3U3
  have hF2 := right_ne_zero_of_mul hclF2; have hG2 := right_ne_zero_of_mul hclG2
  have hq0U3 := right_ne_zero_of_mul hclq0U3
  have hq1U3 := right_ne_zero_of_mul hclq1U3; have hq2U3 := right_ne_zero_of_mul hclq2U3
  have hp2U3 := right_ne_zero_of_mul hclp2U3; have hq3U3 := right_ne_zero_of_mul hclq3U3
  have hqU2 : ∀ k : Fin 4, eval (upperProf P a 2) (rename (shiftS3 k) q) ≠ 0 := fun k ↦ by
    have hk := (Finset.prod_ne_zero_iff.mp hclqU2) k (Finset.mem_univ k)
    rw [eval_clearedUpperEval 2 (deg_le_one_rename_shiftS3 k hqd hqS) a (fun j _ ↦ haA j)] at hk
    exact right_ne_zero_of_mul hk
  -- Constants at `a` independent of `(x, y) = (e02V, e12V)`:
  let c1L0 := eval (a ∘ lowerInitSub 0) p / eval (a ∘ lowerInitSub 0) q
  have hc1_L012 (m : Fin 5) (hm : m = 0 ∨ m = 1 ∨ m = 2) :
      eval (a ∘ lowerInitSub m) (AllZeroHyp.A011 P) = c1L0 * eval (a ∘ lowerInitSub m) G := by
    have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub m)) hq_a11
    simp only [map_mul] at h1
    have hqeq : eval (a ∘ lowerInitSub m) q = eval (a ∘ lowerInitSub 0) q := by
      rcases hm with rfl | rfl | rfl
      · rfl
      · rw [(eval_L012_eq_of_S3 hqS a).1, (eval_L012_eq_of_S3 hqS a).2]
      · exact (eval_L012_eq_of_S3 hqS a).1.symm
    have hpeq : eval (a ∘ lowerInitSub m) p = eval (a ∘ lowerInitSub 0) p := by
      rcases hm with rfl | rfl | rfl
      · rfl
      · rw [(eval_L012_eq_of_S3 hpS a).1, (eval_L012_eq_of_S3 hpS a).2]
      · exact (eval_L012_eq_of_S3 hpS a).1.symm
    rw [hqeq, hpeq] at h1; dsimp only [c1L0]; field_simp [hq0L0]; linear_combination h1
  let d1L0 := eval (a ∘ lowerInitSub 0) (rename (shiftS3 1) p) / eval (a ∘ lowerInitSub 0) (rename (shiftS3 1) q)
  let d1L1 := eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) p) / eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) q)
  have hd1_L0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.B111 P) = d1L0 * eval (a ∘ lowerInitSub 0) F := by
    have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 0)) hq1_b11
    simp only [map_mul] at h1; dsimp only [d1L0]; field_simp [hq1L0]; linear_combination h1
  have hd1_L12 (m : Fin 5) (hm : m = 1 ∨ m = 2) :
      eval (a ∘ lowerInitSub m) (AllZeroHyp.B111 P) = d1L1 * eval (a ∘ lowerInitSub m) F := by
    have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub m)) hq1_b11
    simp only [map_mul] at h1
    rcases hm with rfl | rfl
    · dsimp only [d1L1]; field_simp [hq1L1]; linear_combination h1
    · rw [← eval_L1_shift1_eq_L2_shift1 hqS a, ← eval_L1_shift1_eq_L2_shift1 hpS a] at h1
      dsimp only [d1L1]; field_simp [hq1L1]; linear_combination h1
  let c0L0 := 1 + a w0V * c1L0
  have hc0L0_ne : c0L0 ≠ 0 := by
    intro h0; apply hGA0; rw [hc1_L012 0 (Or.inl rfl)]
    dsimp only [c0L0] at h0; linear_combination eval (a ∘ lowerInitSub 0) G * h0
  let c0n := a w0V * eval (a ∘ lowerInitSub 0) F / (eval (a ∘ lowerInitSub 0) G * c0L0)
  let c1n := a w0V * eval (a ∘ lowerInitSub 1) F / (eval (a ∘ lowerInitSub 1) G * c0L0)
  have hc0n_ne : c0n ≠ 0 := div_ne_zero (mul_ne_zero hw0 hFL0) (mul_ne_zero hGL0 hc0L0_ne)
  have hc1n_ne : c1n ≠ 0 := div_ne_zero (mul_ne_zero hw0 hFL1) (mul_ne_zero hGL1 hc0L0_ne)
  let g2 : Fin 4 → K := fun k ↦ eval (upperProf P a 2) (rename (shiftS3 k) p) / eval (upperProf P a 2) (rename (shiftS3 k) q)
  let g30 := eval (upperProf P a 3) p / eval (upperProf P a 3) q
  let r10 := eval (upperProf P a 3) (rename (shiftS3 1) p0) / eval (upperProf P a 3) (rename (shiftS3 1) q1)
  let r11 := eval (upperProf P a 3) (rename (shiftS3 1) p1) / eval (upperProf P a 3) (rename (shiftS3 1) q1)
  let r20 := eval (upperProf P a 3) (rename (shiftS3 2) p0) / eval (upperProf P a 3) (rename (shiftS3 2) q1)
  let r21 := eval (upperProf P a 3) (rename (shiftS3 2) p1) / eval (upperProf P a 3) (rename (shiftS3 2) q1)
  let r30 := eval (upperProf P a 3) (rename (shiftS3 3) p0) / eval (upperProf P a 3) (rename (shiftS3 3) q1)
  let r31 := eval (upperProf P a 3) (rename (shiftS3 3) p1) / eval (upperProf P a 3) (rename (shiftS3 3) q1)
  have hr20_ne : r20 ≠ 0 := div_ne_zero hp2U3 hq2U3
  -- Define 2-var polynomials in `(X 0, X 1) = (x, y)`:
  let L0x : MvPolynomial (Fin 2) K := 1 + C d1L0 * X 0
  let L1y : MvPolynomial (Fin 2) K := 1 + C d1L1 * X 1
  let Z2n : MvPolynomial (Fin 2) K := C (-a w0V * eval (a ∘ lowerInitSub 2) F) * L1y
  let A1L2p : MvPolynomial (Fin 2) K :=
    C (a w0V * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P)) +
    X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) + a w0V * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P))
  let D2xy : MvPolynomial (Fin 2) K := X 1 * C (eval (a ∘ lowerInitSub 2) G * c0L0) + X 0 * A1L2p
  let P2 : MvPolynomial (Fin 2) K :=
    X 0 ^ 2 * X 1 ^ 2 * Z2n * (C (eval (upperProf P a 2) G * c1n * (g2 0 - g30)) * L1y) +
    X 0 ^ 2 * Z2n * (C (eval (upperProf P a 2) G * c1n ^ 2) * L1y ^ 2 * (X 1 * C (g2 1 - r11) - C r10)) -
    X 1 ^ 2 * Z2n * (C (eval (upperProf P a 2) G * c0n * c1n) * L0x * L1y * (X 0 * C (g2 2 - r21) - C r20)) +
    X 1 ^ 3 * (C (eval (upperProf P a 2) F * c0n) * L0x * (X 0 * Z2n * C (g2 3 - r31) - D2xy * C r30))
  let G2 : MvPolynomial (Fin 2) K :=
    X 0 * X 1 * L0x * L1y * D2xy * emb2XY a (lowerA4 (polyFn P) 0) * emb2XY a (lowerA4 (polyFn P) 1) *
    emb2XY a (lowerA4 (polyFn P) 2) * emb2XY a (clearedUpperEval P 3 G)
  have hG2_ne : G2 ≠ 0 := by
    have hne0 (R : MvPolynomial (Fin 2) K) (h : eval (fun _ ↦ 0) R ≠ 0) : R ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])
    have hD2_ne : D2xy ≠ 0 := fun h0 ↦ by
      have := congrArg (MvPolynomial.eval ![0, 1]) h0
      simp only [D2xy, map_zero, map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero, one_mul] at this
      exact mul_ne_zero hGL2 hc0L0_ne this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (X_ne_zero 0) (X_ne_zero 1)) (hne0 L0x (by simp [L0x]))) (hne0 L1y (by simp [L1y]))) hD2_ne)
      (emb2XY_ne_zero a (haA 0))) (emb2XY_ne_zero a (haA 1))) (emb2XY_ne_zero a (haA 2)))
      (emb2XY_ne_zero a hclG3)
  have hP2_zero : P2 = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG2_ne fun f hf ↦ by
    simp only [G2, L0x, L1y, map_mul, map_add, map_one, eval_X, eval_C, eval_emb2XY, mul_ne_zero_iff] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx0, hy0⟩, hL0x⟩, hL1y⟩, hD2nz⟩, hA0xy⟩, hA1xy⟩, hA2xy⟩, hclG3xy⟩ := hf
    set x := f 0; set y := f 1; set axy := update (update a e02V x) e12V y
    have hind := step4_xy_indep hMA a x y
    have hA0_L0 : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.A0 P) = x * eval (a ∘ lowerInitSub 0) G * c0L0 := by
      rw [hb.A0_decomp, hA010]
      simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, Function.comp,
        show lowerInitSub 0 w23SubB = w0V from by decide, show lowerInitSub 0 (w3Sub 1) = e02V from by decide]
      have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
      have he02' : axy e02V = x := by dsimp only [axy]; simp [update_of_ne (by decide : e02V ≠ e12V)]
      rw [hw0', he02', hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.A001_dead),
        hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.A011_dead), hc1_L012 0 (Or.inl rfl)]
      dsimp only [c0L0]; ring
    have hB1_L0 : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.B1 P) = a w0V * eval (a ∘ lowerInitSub 0) F * (1 + d1L0 * x) := by
      rw [hb.B1_decomp, hB101]
      simp only [map_add, map_mul, map_zero, eval_X, mul_zero, add_zero, Function.comp,
        show lowerInitSub 0 w23SubB = w0V from by decide, show lowerInitSub 0 (w3Sub 1) = e02V from by decide]
      have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
      have he02' : axy e02V = x := by dsimp only [axy]; simp [update_of_ne (by decide : e02V ≠ e12V)]
      rw [hw0', he02', hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.B110_dead),
        hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.B111_dead), hd1_L0]; ring
    have hA0_L1 : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.A0 P) = y * eval (a ∘ lowerInitSub 1) G * c0L0 := by
      rw [hb.A0_decomp, hA010]
      simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, Function.comp,
        show lowerInitSub 1 w23SubB = w0V from by decide, show lowerInitSub 1 (w3Sub 1) = e12V from by decide]
      have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
      have he12' : axy e12V = y := by dsimp only [axy]; simp
      rw [hw0', he12', hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.A001_dead),
        hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.A011_dead), hc1_L012 1 (Or.inr (Or.inl rfl))]
      dsimp only [c0L0]; ring
    have hB1_L1 : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.B1 P) = a w0V * eval (a ∘ lowerInitSub 1) F * (1 + d1L1 * y) := by
      rw [hb.B1_decomp, hB101]
      simp only [map_add, map_mul, map_zero, eval_X, mul_zero, add_zero, Function.comp,
        show lowerInitSub 1 w23SubB = w0V from by decide, show lowerInitSub 1 (w3Sub 1) = e12V from by decide]
      have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
      have he12' : axy e12V = y := by dsimp only [axy]; simp
      rw [hw0', he12', hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.B110_dead),
        hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.B111_dead), hd1_L12 1 (Or.inl rfl)]; ring
    have hZ2_xy : lowerZ P id axy 2 = x * ((-a w0V * eval (a ∘ lowerInitSub 2) F) * (1 + d1L1 * y)) / eval f D2xy := by
      have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
      have he02' : axy e02V = x := by dsimp only [axy]; simp [update_of_ne (by decide : e02V ≠ e12V)]
      have he12' : axy e12V = y := by dsimp only [axy]; simp
      have hB2 : eval axy (lowerB4 (polyFn P) 2) = x * a w0V * eval (a ∘ lowerInitSub 2) F * (1 + d1L1 * y) := by
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hb.B_eq, hb.B1_decomp, hB101]
        simp only [map_add, map_mul, map_zero, eval_X, mul_zero, add_zero, Function.comp,
          show lowerInitSub 2 (w3Sub 0) = e02V from by decide, show lowerInitSub 2 w23SubB = w0V from by decide,
          show lowerInitSub 2 (w3Sub 1) = e12V from by decide, hw0', he02', he12']
        rw [hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead hb.B110_dead),
          hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead hb.B111_dead), hd1_L12 2 (Or.inr rfl)]; ring
      have hA2 : eval axy (lowerA4 (polyFn P) 2) = eval f D2xy := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, hb.A_eq, hb.A0_decomp, hb.A1_decomp, hA010]
        simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, Function.comp,
          show lowerInitSub 2 (w3Sub 0) = e02V from by decide, show lowerInitSub 2 w23SubB = w0V from by decide,
          show lowerInitSub 2 (w3Sub 1) = e12V from by decide, hw0', he02', he12']
        rw [hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead hb.A001_dead),
          hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead hb.A011_dead),
          hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead (A1_sub_dead hb).1),
          hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead (A1_sub_dead hb).2.1),
          hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead (A1_sub_dead hb).2.2), hc1_L012 2 (Or.inr (Or.inr rfl))]
        simp only [D2xy, A1L2p, map_add, map_mul, eval_X, eval_C]; dsimp only [c0L0, x, y]; ring
      unfold lowerZ; simp only [Function.comp_id, hB2, hA2]; ring
    have hU3_w03 : upperProf P axy 3 w03SubB = y := by
      rw [upperProf_eq_of_lt_eq P axy 3 w03SubB e12V (by decide) (by decide)]; simp [axy]
    have hU3_w13 : upperProf P axy 3 w13SubB = x := by
      rw [upperProf_eq_of_lt_eq P axy 3 w13SubB e02V (by decide) (by decide)]
      dsimp only [axy]; simp [update_of_ne (by decide : e02V ≠ e12V)]
    have hU3_y2 : upperProf P axy 3 (w3Sub 2) = lowerZ P id axy 2 := by
      rw [← show upSlot 3 2 = w3Sub 2 by decide]; exact upperProf_upSlot P axy (by decide : (2 : Fin 5) ≠ 3)
    have hqU3_0 : eval (upperProf P axy 3) (rename (shiftS3 0) q) = eval (upperProf P a 3) q := by
      have hn := hsh0_no q hqS
      rw [hind.2.1 (hshS12 0 hqS) hn.1 hn.2.1 hn.2.2, rename_shiftS3_zero]
    have hpU3_0 : eval (upperProf P axy 3) (rename (shiftS3 0) p) = eval (upperProf P a 3) p := by
      have hn := hsh0_no p hpS
      rw [hind.2.1 (hshS12 0 hpS) hn.1 hn.2.1 hn.2.2, rename_shiftS3_zero]
    have hqU3_1 : eval (upperProf P axy 3) (rename (shiftS3 1) q) = y * eval (upperProf P a 3) (rename (shiftS3 1) q1) := by
      have hn := hsh_no3 1 hq1S hq1_no3
      rw [hq_eq, map_mul, rename_X, show shiftS3 1 (w1Sub 3) = w03SubB from by decide,
        map_mul, eval_X, hU3_w03, hind.2.1 (hshS12 1 hq1S) hn.1 hn.2.1 hn.2.2]
    have hpU3_1 : eval (upperProf P axy 3) (rename (shiftS3 1) p) =
        eval (upperProf P a 3) (rename (shiftS3 1) p0) + y * eval (upperProf P a 3) (rename (shiftS3 1) p1) := by
      have hn0 := hsh_no3 1 hp0S hp0_no3; have hn1 := hsh_no3 1 hp1S hp1_no3
      rw [hp_eq, map_add, map_mul, rename_X, show shiftS3 1 (w1Sub 3) = w03SubB from by decide,
        map_add, map_mul, eval_X, hU3_w03, hind.2.1 (hshS12 1 hp0S) hn0.1 hn0.2.1 hn0.2.2,
        hind.2.1 (hshS12 1 hp1S) hn1.1 hn1.2.1 hn1.2.2]
    have hqU3_2 : eval (upperProf P axy 3) (rename (shiftS3 2) q) = x * eval (upperProf P a 3) (rename (shiftS3 2) q1) := by
      have hn := hsh_no3 2 hq1S hq1_no3
      rw [hq_eq, map_mul, rename_X, show shiftS3 2 (w1Sub 3) = w13SubB from by decide,
        map_mul, eval_X, hU3_w13, hind.2.1 (hshS12 2 hq1S) hn.1 hn.2.1 hn.2.2]
    have hpU3_2 : eval (upperProf P axy 3) (rename (shiftS3 2) p) =
        eval (upperProf P a 3) (rename (shiftS3 2) p0) + x * eval (upperProf P a 3) (rename (shiftS3 2) p1) := by
      have hn0 := hsh_no3 2 hp0S hp0_no3; have hn1 := hsh_no3 2 hp1S hp1_no3
      rw [hp_eq, map_add, map_mul, rename_X, show shiftS3 2 (w1Sub 3) = w13SubB from by decide,
        map_add, map_mul, eval_X, hU3_w13, hind.2.1 (hshS12 2 hp0S) hn0.1 hn0.2.1 hn0.2.2,
        hind.2.1 (hshS12 2 hp1S) hn1.1 hn1.2.1 hn1.2.2]
    have hqU3_3 : eval (upperProf P axy 3) (rename (shiftS3 3) q) = lowerZ P id axy 2 * eval (upperProf P a 3) (rename (shiftS3 3) q1) := by
      have hn := hsh_no3 3 hq1S hq1_no3
      rw [hq_eq, map_mul, rename_X, show shiftS3 3 (w1Sub 3) = w3Sub 2 from by decide,
        map_mul, eval_X, hU3_y2, hind.2.1 (hshS12 3 hq1S) hn.1 hn.2.1 hn.2.2]
    have hpU3_3 : eval (upperProf P axy 3) (rename (shiftS3 3) p) =
        eval (upperProf P a 3) (rename (shiftS3 3) p0) + lowerZ P id axy 2 * eval (upperProf P a 3) (rename (shiftS3 3) p1) := by
      have hn0 := hsh_no3 3 hp0S hp0_no3; have hn1 := hsh_no3 3 hp1S hp1_no3
      rw [hp_eq, map_add, map_mul, rename_X, show shiftS3 3 (w1Sub 3) = w3Sub 2 from by decide,
        map_add, map_mul, eval_X, hU3_y2, hind.2.1 (hshS12 3 hp0S) hn0.1 hn0.2.1 hn0.2.2,
        hind.2.1 (hshS12 3 hp1S) hn1.1 hn1.2.1 hn1.2.2]
    have hA234_xy : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval axy (lowerA4 (polyFn P) m) ≠ 0 := fun m h0 h1 ↦ by
      rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl h1
      · exact hA2xy
      · dsimp only [axy]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 3 (by decide : e12V.1 3 = true),
          comp_update_lower_of_bit_true 3 (by decide : e02V.1 3 = true), ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact haA 3
      · dsimp only [axy]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e12V.1 4 = true),
          comp_update_lower_of_bit_true 4 (by decide : e02V.1 4 = true), ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact haA 4
    have hG3xy : eval (upperProf P axy 3) G ≠ 0 := by
      have hA_other : ∀ k : Fin 5, k ≠ 3 → eval axy (lowerA4 (polyFn P) k) ≠ 0 := fun k hk ↦ by
        rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) k with rfl | rfl | rfl | rfl | rfl
        · exact hA0xy
        · exact hA1xy
        · exact hA234_xy 2 (by decide) (by decide)
        · exact absurd rfl hk
        · exact hA234_xy 4 (by decide) (by decide)
      rw [eval_clearedUpperEval 3 hb.A001_deg axy hA_other] at hclG3xy
      exact right_ne_zero_of_mul hclG3xy
    have hZ2_ne : lowerZ P id axy 2 ≠ 0 := by
      rw [hZ2_xy]
      exact div_ne_zero (mul_ne_zero hx0 (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hw0) hFL2) hL1y)) hD2nz
    have h4 := step4_mB_e01_4 hb hB101 hA010 hpS hqS hq_a11 hq1_b11 hq2_A101 hq3_A110 hq_A111 3 (Or.inl rfl) axy
      hA234_xy (by rw [hA0_L0]; exact mul_ne_zero (mul_ne_zero hx0 hGL0) hc0L0_ne)
      (by rw [hA0_L1]; exact mul_ne_zero (mul_ne_zero hy0 hGL1) hc0L0_ne)
      (by rw [hB1_L0]; exact mul_ne_zero (mul_ne_zero hw0 hFL0) hL0x)
      (by rw [hB1_L1]; exact mul_ne_zero (mul_ne_zero hw0 hFL1) hL1y)
      (by rw [hind.1 (vars_subset_S12_of_dead hb.B110_dead)]; exact hF2)
      (by rw [hind.1 (vars_subset_S12_of_dead hb.A001_dead)]; exact hG2)
      hG3xy (fun k ↦ by rw [hind.1 (hshS12 k hqS)]; exact hqU2 k)
      (fun k ↦ by
        rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) k with rfl | rfl | rfl | rfl
        · rw [hqU3_0]; exact hq0U3
        · rw [hqU3_1]; exact mul_ne_zero hy0 hq1U3
        · rw [hqU3_2]; exact mul_ne_zero hx0 hq2U3
        · rw [hqU3_3]; exact mul_ne_zero hZ2_ne hq3U3)
    dsimp only at h4
    have hc0_xy : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.B1 P) / eval (axy ∘ lowerInitSub 0) (AllZeroHyp.A0 P) =
        c0n * (1 + d1L0 * x) / x := by
      rw [hB1_L0, hA0_L0]; dsimp only [c0n, x]; field_simp [hx0, hGL0, hc0L0_ne]
    have hc1_xy : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (axy ∘ lowerInitSub 1) (AllZeroHyp.A0 P) =
        c1n * (1 + d1L1 * y) / y := by
      rw [hB1_L1, hA0_L1]; dsimp only [c1n, y]; field_simp [hy0, hGL1, hc0L0_ne]
    have hg2_eq (k : Fin 4) :
        eval (upperProf P a 2) (rename (shiftS3 k) p) / eval (upperProf P a 2) (rename (shiftS3 k) q) = g2 k := rfl
    have hg30_eq : eval (upperProf P a 3) p / eval (upperProf P a 3) q = g30 := rfl
    have hg31_eq : (eval (upperProf P a 3) (rename (shiftS3 1) p0) + y * eval (upperProf P a 3) (rename (shiftS3 1) p1)) /
        (y * eval (upperProf P a 3) (rename (shiftS3 1) q1)) = r10 / y + r11 :=
      frac_lin_div _ _ _ _ hy0 hq1U3
    have hg32_eq : (eval (upperProf P a 3) (rename (shiftS3 2) p0) + x * eval (upperProf P a 3) (rename (shiftS3 2) p1)) /
        (x * eval (upperProf P a 3) (rename (shiftS3 2) q1)) = r20 / x + r21 :=
      frac_lin_div _ _ _ _ hx0 hq2U3
    have hg33_eq : (eval (upperProf P a 3) (rename (shiftS3 3) p0) +
          x * (-a w0V * eval (a ∘ lowerInitSub 2) F * (1 + d1L1 * y)) / eval f D2xy *
            eval (upperProf P a 3) (rename (shiftS3 3) p1)) /
        (x * (-a w0V * eval (a ∘ lowerInitSub 2) F * (1 + d1L1 * y)) / eval f D2xy *
          eval (upperProf P a 3) (rename (shiftS3 3) q1)) =
        r30 * eval f D2xy / (x * (-a w0V * eval (a ∘ lowerInitSub 2) F * (1 + d1L1 * y))) + r31 :=
      frac_lin_div_rat _ _ _ _ _ (mul_ne_zero hx0 (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hw0) hFL2) hL1y)) hD2nz hq3U3
    rw [hc0_xy, hc1_xy, hind.1 (vars_subset_S12_of_dead hb.A001_dead),
      hind.1 (vars_subset_S12_of_dead hb.B110_dead),
      hind.1 (hshS12 0 hpS), hind.1 (hshS12 0 hqS), hind.1 (hshS12 1 hpS), hind.1 (hshS12 1 hqS),
      hind.1 (hshS12 2 hpS), hind.1 (hshS12 2 hqS), hind.1 (hshS12 3 hpS), hind.1 (hshS12 3 hqS),
      hg2_eq 0, hg2_eq 1, hg2_eq 2, hg2_eq 3,
      hpU3_0, hqU3_0, hg30_eq, hpU3_1, hqU3_1, hg31_eq, hpU3_2, hqU3_2, hg32_eq,
      hpU3_3, hqU3_3, hZ2_xy, hg33_eq] at h4
    simp only [P2, L0x, L1y, Z2n, map_sub, map_add, map_mul, map_pow, map_one, eval_X, eval_C]
    dsimp only [F, G, x, y] at h4 ⊢
    exact field_clear_mB_q0 (f 0) (f 1) d1L0 d1L1 c0n c1n _ _
      (-a w0V * eval (a ∘ lowerInitSub 2) (B110 P) * (1 + d1L1 * f 1)) (eval f D2xy)
      (g2 0) (g2 1) (g2 2) (g2 3) g30 r10 r11 r20 r21 r30 r31 hx0 hy0
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hw0) hFL2) hL1y) h4
  -- Specialize `P2` to `x = 0`: `eval ![0, y] P2 = y^2 * Py.eval y = 0` → `Py.eval 0 = 0`, contradicting `hr20_ne`!
  let Py : Polynomial K :=
    Polynomial.C (eval (upperProf P a 2) G * c0n * c1n * r20 * (-a w0V * eval (a ∘ lowerInitSub 2) F)) *
      (1 + Polynomial.C d1L1 * Polynomial.X) ^ 2 -
    Polynomial.C (eval (upperProf P a 2) F * c0n * r30 * (eval (a ∘ lowerInitSub 2) G * c0L0)) * Polynomial.X ^ 2
  have hPy0 : Py = 0 := poly_eq_zero_of_eval_zero_outside Py Polynomial.X Polynomial.X_ne_zero fun y hy ↦ by
    have hy0 : y ≠ 0 := by simpa using hy
    have h0 := congrArg (MvPolynomial.eval ![0, y]) hP2_zero
    simp only [P2, L0x, L1y, Z2n, D2xy, A1L2p, map_zero, map_sub, map_add, map_mul, map_pow, map_one,
      eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0
    have hfac : y ^ 2 * Py.eval y = 0 := by
      simp only [Py, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]; linear_combination h0
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hy0)
  have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hPy0
  simp only [Py, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero,
    zero_pow (by decide : 2 ≠ 0), one_pow, mul_one, sub_zero] at h0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hG2 hc0n_ne) hc1n_ne) hr20_ne)
    (mul_ne_zero (neg_ne_zero.mpr hw0) hFL2) h0

set_option maxHeartbeats 800000 in
/-- **Step 4, Case `mB` Kill `{b, u₃}` (`§7.2.2`):** With `evalZeroVar (w1Sub 3) q ≠ 0`,
`(mB-e01-4)` at `r = 3` gives `c₂(U₂) = c₂(U₃)|_{e₀₂=0}`, killing `bSubB` and `w1Sub 3` from `p, q`. -/
private theorem step4_mB_kill_bu3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hB101 : B101 P = 0) (hA010 : A010 P = 0) (hFne : B110 P ≠ 0) (hGne : A001 P ≠ 0)
    {p q : MvPolynomial NonTop4 K} (hpd : ∀ v, p.degreeOf v ≤ 1) (hqd : ∀ v, q.degreeOf v ≤ 1)
    (hqne : q ≠ 0) (hpS : p.vars ⊆ S3) (hqS : q.vars ⊆ S3) (hcop : ∀ d : MvPolynomial NonTop4 K, d ∣ p → d ∣ q → IsUnit d)
    (hq0_ne : evalZeroVar (w1Sub 3) q ≠ 0)
    (hq_a11 : q * AllZeroHyp.A011 P = p * A001 P)
    (hq1_b11 : rename (shiftS3 1) q * AllZeroHyp.B111 P = rename (shiftS3 1) p * B110 P)
    (hq2_A101 : rename (shiftS3 2) q * AllZeroHyp.A101 P = rename (shiftS3 2) p * A001 P)
    (hq3_A110 : rename (shiftS3 3) q * AllZeroHyp.A110 P = rename (shiftS3 3) p * B110 P)
    (hq_A111 : q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q * AllZeroHyp.A111 P =
      q * rename (shiftS3 2) q * rename (shiftS3 1) p * rename (shiftS3 3) p * B110 P +
      rename (shiftS3 1) q * rename (shiftS3 3) q * p * rename (shiftS3 2) p * A001 P) :
    (bSubB ∉ p.vars ∧ bSubB ∉ q.vars) ∧ (w1Sub 3 ∉ p.vars ∧ w1Sub 3 ∉ q.vars) := by
  have hMA := hb.cand.multiAffine
  set F := B110 P; set G := A001 P
  set q0 := evalZeroVar (w1Sub 3) q; set q1 := pderiv (w1Sub 3) q
  set p0 := evalZeroVar (w1Sub 3) p; set p1 := pderiv (w1Sub 3) p
  have hq_eq : q = q0 + X (w1Sub 3) * q1 := by have h1 := eq_X_mul_pderiv_add_evalZeroVar (hqd (w1Sub 3)); linear_combination h1
  have hp_eq : p = p0 + X (w1Sub 3) * p1 := by have h1 := eq_X_mul_pderiv_add_evalZeroVar (hpd (w1Sub 3)); linear_combination h1
  have hq0_deg : ∀ v, q0.degreeOf v ≤ 1 := deg_le_one_ez hqd _
  have hq0S : q0.vars ⊆ S3 := fun v hv ↦ hqS (by by_contra hn; exact notMem_vars_ez_of_notMem _ _ _ hn hv)
  have hq1S : q1.vars ⊆ S3 := fun v hv ↦ hqS (vars_pderiv_sub _ _ hv)
  have hp0S : p0.vars ⊆ S3 := fun v hv ↦ hpS (by by_contra hn; exact notMem_vars_ez_of_notMem _ _ _ hn hv)
  have hp1S : p1.vars ⊆ S3 := fun v hv ↦ hpS (vars_pderiv_sub _ _ hv)
  have hq0_no3 : w1Sub 3 ∉ q0.vars := notMem_vars_evalZeroVar _ _
  have hq1_no3 : w1Sub 3 ∉ q1.vars := notMem_vars_pderiv_of_degreeOf_le_one (hqd (w1Sub 3))
  have hp0_no3 : w1Sub 3 ∉ p0.vars := notMem_vars_evalZeroVar _ _
  have hp1_no3 : w1Sub 3 ∉ p1.vars := notMem_vars_pderiv_of_degreeOf_le_one (hpd (w1Sub 3))
  have hshS12 (k : Fin 4) {R : MvPolynomial NonTop4 K} (hRS : R.vars ⊆ S3) : (rename (shiftS3 k) R).vars ⊆ S12 :=
    fun v hv ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename (shiftS3 k) R hv)
      have hwS := hRS hw; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hwS
      fin_cases k <;> rcases hwS with rfl | rfl | rfl <;> decide
  have hsh_no3 (k : Fin 4) {R : MvPolynomial NonTop4 K} (hRS : R.vars ⊆ S3) (hR3 : w1Sub 3 ∉ R.vars) :
      w03SubB ∉ (rename (shiftS3 k) R).vars ∧ w13SubB ∉ (rename (shiftS3 k) R).vars ∧ w3Sub 2 ∉ (rename (shiftS3 k) R).vars := by
    have hmem (u : NonTop4) (hu : u = w03SubB ∨ u = w13SubB ∨ u = w3Sub 2) : u ∉ (rename (shiftS3 k) R).vars := fun hm ↦ by
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename (shiftS3 k) R hm)
      have hwS := hRS hw; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hwS
      rcases hwS with rfl | rfl | rfl
      · fin_cases k <;> rcases hu with rfl | rfl | rfl <;> exact absurd heq (by decide)
      · fin_cases k <;> rcases hu with rfl | rfl | rfl <;> exact absurd heq (by decide)
      · exact hR3 hw
    exact ⟨hmem _ (Or.inl rfl), hmem _ (Or.inr (Or.inl rfl)), hmem _ (Or.inr (Or.inr rfl))⟩
  have hsh0_no (R : MvPolynomial NonTop4 K) (hRS : R.vars ⊆ S3) :
      w03SubB ∉ (rename (shiftS3 0) R).vars ∧ w13SubB ∉ (rename (shiftS3 0) R).vars ∧ w3Sub 2 ∉ (rename (shiftS3 0) R).vars := by
    have hmem (u : NonTop4) (hu : u = w03SubB ∨ u = w13SubB ∨ u = w3Sub 2) : u ∉ (rename (shiftS3 0) R).vars := fun hm ↦ by
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename (shiftS3 0) R hm)
      have hwS := hRS hw; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hwS
      rcases hwS with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> exact absurd heq (by decide)
    exact ⟨hmem _ (Or.inl rfl), hmem _ (Or.inr (Or.inl rfl)), hmem _ (Or.inr (Or.inr rfl))⟩
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  have hGA_ne : rename (lowerInitSub 0) G + X w0V * rename (lowerInitSub 0) (AllZeroHyp.A011 P) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (evalZeroVar w0V) h0
    dsimp only [G] at h1
    simp only [map_zero, map_add, map_mul, evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 0 w23SubB = w0V) hb.A001_dead.2.2] at h1
    exact rename_lowerInitSub_ne_zero 0 hGne h1
  -- Prove polynomial identity: `(directInit 2) (shiftS3 2 p) * (directInit 3) (shiftS3 2 q0) = (directInit 2) (shiftS3 2 q) * (directInit 3) (shiftS3 2 p0)`!
  have hU2_eq_U3 :
      rename (directInit 2) (rename (shiftS3 2) p) * rename (directInit 3) (rename (shiftS3 2) q0) =
      rename (directInit 2) (rename (shiftS3 2) q) * rename (directInit 3) (rename (shiftS3 2) p0) := by
    let G_op3 : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, lowerA4 (polyFn P) m) * X w0V *
      rename (lowerInitSub 0) F * rename (lowerInitSub 1) F * rename (lowerInitSub 2) F *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G * rename (lowerInitSub 2) G *
      (rename (lowerInitSub 0) G + X w0V * rename (lowerInitSub 0) (AllZeroHyp.A011 P)) *
      rename (lowerInitSub 0) q * rename (lowerInitSub 0) (rename (shiftS3 1) q) *
      rename (lowerInitSub 1) (rename (shiftS3 1) q) *
      clearedUpperEval P 2 F * clearedUpperEval P 2 G * clearedUpperEval P 3 G *
      (∏ k : Fin 4, clearedUpperEval P 2 (rename (shiftS3 k) q)) *
      clearedUpperEval P 3 q *
      clearedUpperEval P 3 (rename (shiftS3 1) q0) *
      clearedUpperEval P 3 (rename (shiftS3 2) q0) *
      clearedUpperEval P 3 (rename (shiftS3 3) q0)
    have hG_op3_ne : G_op3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (X_ne_zero _))
      (rename_lowerInitSub_ne_zero 0 hFne)) (rename_lowerInitSub_ne_zero 1 hFne)) (rename_lowerInitSub_ne_zero 2 hFne))
      (rename_lowerInitSub_ne_zero 0 hGne)) (rename_lowerInitSub_ne_zero 1 hGne)) (rename_lowerInitSub_ne_zero 2 hGne))
      hGA_ne)
      (rename_lowerInitSub_ne_zero 0 hqne))
      (rename_lowerInitSub_ne_zero 0 (rename_shiftS3_ne_zero 1 hqS hqne)))
      (rename_lowerInitSub_ne_zero 1 (rename_shiftS3_ne_zero 1 hqS hqne)))
      (clearedUpperEval_ne_zero hb.cand 2 hb.B110_deg hFne)) (clearedUpperEval_ne_zero hb.cand 2 hb.A001_deg hGne))
      (clearedUpperEval_ne_zero hb.cand 3 hb.A001_deg hGne))
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ clearedUpperEval_ne_zero hb.cand 2 (deg_le_one_rename_shiftS3 k hqd hqS) (rename_shiftS3_ne_zero k hqS hqne)))
      (clearedUpperEval_ne_zero hb.cand 3 hqd hqne))
      (clearedUpperEval_ne_zero hb.cand 3 (deg_le_one_rename_shiftS3 1 hq0_deg hq0S) (rename_shiftS3_ne_zero 1 hq0S hq0_ne)))
      (clearedUpperEval_ne_zero hb.cand 3 (deg_le_one_rename_shiftS3 2 hq0_deg hq0S) (rename_shiftS3_ne_zero 2 hq0S hq0_ne)))
      (clearedUpperEval_ne_zero hb.cand 3 (deg_le_one_rename_shiftS3 3 hq0_deg hq0S) (rename_shiftS3_ne_zero 3 hq0S hq0_ne))
    apply sub_eq_zero.mp; refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_op3_ne fun a ha ↦ ?_
    simp only [G_op3, map_mul, map_add, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haA', hw0⟩, hFL0⟩, hFL1⟩, hFL2⟩, hGL0⟩, hGL1⟩, hGL2⟩, hGA0⟩,
      hq0L0⟩, hq1L0⟩, hq1L1⟩, hclF2⟩, hclG2⟩, hclG3⟩, hclqU2⟩, hclq0U3⟩, hclq1U3⟩, hclq2U3⟩, hclq3U3⟩ := ha
    rw [← eval_rename] at hq1L0 hq1L1
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp haA') m (Finset.mem_univ m)
    rw [eval_clearedUpperEval 2 hb.B110_deg a (fun k _ ↦ haA k)] at hclF2
    rw [eval_clearedUpperEval 2 hb.A001_deg a (fun k _ ↦ haA k)] at hclG2
    rw [eval_clearedUpperEval 3 hqd a (fun k _ ↦ haA k)] at hclq0U3
    rw [eval_clearedUpperEval 3 (deg_le_one_rename_shiftS3 1 hq0_deg hq0S) a (fun k _ ↦ haA k)] at hclq1U3
    rw [eval_clearedUpperEval 3 (deg_le_one_rename_shiftS3 2 hq0_deg hq0S) a (fun k _ ↦ haA k)] at hclq2U3
    rw [eval_clearedUpperEval 3 (deg_le_one_rename_shiftS3 3 hq0_deg hq0S) a (fun k _ ↦ haA k)] at hclq3U3
    have hF2 := right_ne_zero_of_mul hclF2; have hG2 := right_ne_zero_of_mul hclG2
    have hq0U3 := right_ne_zero_of_mul hclq0U3; have hq1U3 := right_ne_zero_of_mul hclq1U3
    have hq2U3 := right_ne_zero_of_mul hclq2U3; have hq3U3 := right_ne_zero_of_mul hclq3U3
    have hqU2 : ∀ k : Fin 4, eval (upperProf P a 2) (rename (shiftS3 k) q) ≠ 0 := fun k ↦ by
      have hk := (Finset.prod_ne_zero_iff.mp hclqU2) k (Finset.mem_univ k)
      rw [eval_clearedUpperEval 2 (deg_le_one_rename_shiftS3 k hqd hqS) a (fun j _ ↦ haA j)] at hk
      exact right_ne_zero_of_mul hk
    let c1L0 := eval (a ∘ lowerInitSub 0) p / eval (a ∘ lowerInitSub 0) q
    have hc1_L012 (m : Fin 5) (hm : m = 0 ∨ m = 1 ∨ m = 2) :
        eval (a ∘ lowerInitSub m) (AllZeroHyp.A011 P) = c1L0 * eval (a ∘ lowerInitSub m) G := by
      have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub m)) hq_a11
      simp only [map_mul] at h1
      have hqeq : eval (a ∘ lowerInitSub m) q = eval (a ∘ lowerInitSub 0) q := by
        rcases hm with rfl | rfl | rfl
        · rfl
        · rw [(eval_L012_eq_of_S3 hqS a).1, (eval_L012_eq_of_S3 hqS a).2]
        · exact (eval_L012_eq_of_S3 hqS a).1.symm
      have hpeq : eval (a ∘ lowerInitSub m) p = eval (a ∘ lowerInitSub 0) p := by
        rcases hm with rfl | rfl | rfl
        · rfl
        · rw [(eval_L012_eq_of_S3 hpS a).1, (eval_L012_eq_of_S3 hpS a).2]
        · exact (eval_L012_eq_of_S3 hpS a).1.symm
      rw [hqeq, hpeq] at h1; dsimp only [c1L0]; field_simp [hq0L0]; linear_combination h1
    let d1L0 := eval (a ∘ lowerInitSub 0) (rename (shiftS3 1) p) / eval (a ∘ lowerInitSub 0) (rename (shiftS3 1) q)
    let d1L1 := eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) p) / eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) q)
    have hd1_L0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.B111 P) = d1L0 * eval (a ∘ lowerInitSub 0) F := by
      have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 0)) hq1_b11
      simp only [map_mul] at h1; dsimp only [d1L0]; field_simp [hq1L0]; linear_combination h1
    have hd1_L12 (m : Fin 5) (hm : m = 1 ∨ m = 2) :
        eval (a ∘ lowerInitSub m) (AllZeroHyp.B111 P) = d1L1 * eval (a ∘ lowerInitSub m) F := by
      have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub m)) hq1_b11
      simp only [map_mul] at h1
      rcases hm with rfl | rfl
      · dsimp only [d1L1]; field_simp [hq1L1]; linear_combination h1
      · rw [← eval_L1_shift1_eq_L2_shift1 hqS a, ← eval_L1_shift1_eq_L2_shift1 hpS a] at h1
        dsimp only [d1L1]; field_simp [hq1L1]; linear_combination h1
    let c0L0 := 1 + a w0V * c1L0
    have hc0L0_ne : c0L0 ≠ 0 := fun h0 ↦ by
      apply hGA0; rw [hc1_L012 0 (Or.inl rfl)]; dsimp only [c0L0] at h0; linear_combination eval (a ∘ lowerInitSub 0) G * h0
    let c0n := a w0V * eval (a ∘ lowerInitSub 0) F / (eval (a ∘ lowerInitSub 0) G * c0L0)
    let c1n := a w0V * eval (a ∘ lowerInitSub 1) F / (eval (a ∘ lowerInitSub 1) G * c0L0)
    have hc0n_ne : c0n ≠ 0 := div_ne_zero (mul_ne_zero hw0 hFL0) (mul_ne_zero hGL0 hc0L0_ne)
    have hc1n_ne : c1n ≠ 0 := div_ne_zero (mul_ne_zero hw0 hFL1) (mul_ne_zero hGL1 hc0L0_ne)
    let g2 : Fin 4 → K := fun k ↦ eval (upperProf P a 2) (rename (shiftS3 k) p) / eval (upperProf P a 2) (rename (shiftS3 k) q)
    let g30 := eval (upperProf P a 3) p / eval (upperProf P a 3) q
    let L0x : MvPolynomial (Fin 2) K := 1 + C d1L0 * X 0
    let L1y : MvPolynomial (Fin 2) K := 1 + C d1L1 * X 1
    let Z2n : MvPolynomial (Fin 2) K := C (-a w0V * eval (a ∘ lowerInitSub 2) F) * L1y
    let A1L2p : MvPolynomial (Fin 2) K :=
      C (a w0V * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A110 P)) +
      X 1 * C (eval (a ∘ lowerInitSub 2) (AllZeroHyp.A101 P) + a w0V * eval (a ∘ lowerInitSub 2) (AllZeroHyp.A111 P))
    let D2xy : MvPolynomial (Fin 2) K := X 1 * C (eval (a ∘ lowerInitSub 2) G * c0L0) + X 0 * A1L2p
    let Q1y : MvPolynomial (Fin 2) K :=
      C (eval (upperProf P a 3) (rename (shiftS3 1) q0)) + X 1 * C (eval (upperProf P a 3) (rename (shiftS3 1) q1))
    let P1y : MvPolynomial (Fin 2) K :=
      C (eval (upperProf P a 3) (rename (shiftS3 1) p0)) + X 1 * C (eval (upperProf P a 3) (rename (shiftS3 1) p1))
    let Q2x : MvPolynomial (Fin 2) K :=
      C (eval (upperProf P a 3) (rename (shiftS3 2) q0)) + X 0 * C (eval (upperProf P a 3) (rename (shiftS3 2) q1))
    let P2x : MvPolynomial (Fin 2) K :=
      C (eval (upperProf P a 3) (rename (shiftS3 2) p0)) + X 0 * C (eval (upperProf P a 3) (rename (shiftS3 2) p1))
    let Q3xy : MvPolynomial (Fin 2) K :=
      D2xy * C (eval (upperProf P a 3) (rename (shiftS3 3) q0)) + X 0 * Z2n * C (eval (upperProf P a 3) (rename (shiftS3 3) q1))
    let P3xy : MvPolynomial (Fin 2) K :=
      D2xy * C (eval (upperProf P a 3) (rename (shiftS3 3) p0)) + X 0 * Z2n * C (eval (upperProf P a 3) (rename (shiftS3 3) p1))
    let Poly3 : MvPolynomial (Fin 2) K :=
      X 0 * X 1 * Q1y * Q2x * Q3xy * (C (eval (upperProf P a 2) G * c1n * (g2 0 - g30)) * L1y) +
      X 0 * Q2x * Q3xy * (C (eval (upperProf P a 2) G * c1n ^ 2) * L1y ^ 2 * (C (g2 1) * Q1y - P1y)) -
      X 1 * Q1y * Q3xy * (C (eval (upperProf P a 2) G * c0n * c1n) * L0x * L1y * (C (g2 2) * Q2x - P2x)) +
      X 1 ^ 2 * Q1y * Q2x * (C (eval (upperProf P a 2) F * c0n) * L0x * (C (g2 3) * Q3xy - P3xy))
    let G2 : MvPolynomial (Fin 2) K :=
      X 0 * X 1 * L0x * L1y * D2xy * Q1y * Q2x * Q3xy *
      emb2XY a (lowerA4 (polyFn P) 0) * emb2XY a (lowerA4 (polyFn P) 1) *
      emb2XY a (lowerA4 (polyFn P) 2) * emb2XY a (clearedUpperEval P 3 G)
    have hG2_ne : G2 ≠ 0 := by
      have hne0 (R : MvPolynomial (Fin 2) K) (h : eval (fun _ ↦ 0) R ≠ 0) : R ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])
      have hD2_ne : D2xy ≠ 0 := fun h0 ↦ by
        have := congrArg (MvPolynomial.eval ![0, 1]) h0
        simp only [D2xy, map_zero, map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, add_zero, one_mul] at this
        exact mul_ne_zero hGL2 hc0L0_ne this
      have hQ3_ne : Q3xy ≠ 0 := fun h0 ↦ by
        have := congrArg (MvPolynomial.eval ![0, 1]) h0
        simp only [Q3xy, D2xy, map_zero, map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, add_zero, one_mul] at this
        exact mul_ne_zero (mul_ne_zero hGL2 hc0L0_ne) hq3U3 this
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
        (hne0 L0x (by simp [L0x]))) (hne0 L1y (by simp [L1y]))) hD2_ne)
        (hne0 Q1y (by simpa [Q1y] using hq1U3))) (hne0 Q2x (by simpa [Q2x] using hq2U3))) hQ3_ne)
        (emb2XY_ne_zero a (haA 0))) (emb2XY_ne_zero a (haA 1))) (emb2XY_ne_zero a (haA 2)))
        (emb2XY_ne_zero a hclG3)
    have hPoly3_zero : Poly3 = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG2_ne fun f hf ↦ by
      simp only [G2, L0x, L1y, map_mul, map_add, map_one, eval_X, eval_C, eval_emb2XY, mul_ne_zero_iff] at hf
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx0, hy0⟩, hL0x⟩, hL1y⟩, hD2nz⟩, hQ1nz⟩, hQ2nz⟩, hQ3nz⟩, hA0xy⟩, hA1xy⟩, hA2xy⟩, hclG3xy⟩ := hf
      set x := f 0; set y := f 1; set axy := update (update a e02V x) e12V y
      have hind := step4_xy_indep hMA a x y
      have hA0_L0 : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.A0 P) = x * eval (a ∘ lowerInitSub 0) G * c0L0 := by
        rw [hb.A0_decomp, hA010]
        simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, Function.comp,
          show lowerInitSub 0 w23SubB = w0V from by decide, show lowerInitSub 0 (w3Sub 1) = e02V from by decide]
        have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
        have he02' : axy e02V = x := by dsimp only [axy]; simp [update_of_ne (by decide : e02V ≠ e12V)]
        rw [hw0', he02', hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.A001_dead),
          hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.A011_dead), hc1_L012 0 (Or.inl rfl)]; dsimp only [c0L0]; ring
      have hB1_L0 : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.B1 P) = a w0V * eval (a ∘ lowerInitSub 0) F * (1 + d1L0 * x) := by
        rw [hb.B1_decomp, hB101]
        simp only [map_add, map_mul, map_zero, eval_X, mul_zero, add_zero, Function.comp,
          show lowerInitSub 0 w23SubB = w0V from by decide, show lowerInitSub 0 (w3Sub 1) = e02V from by decide]
        have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
        have he02' : axy e02V = x := by dsimp only [axy]; simp [update_of_ne (by decide : e02V ≠ e12V)]
        rw [hw0', he02', hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.B110_dead),
          hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.B111_dead), hd1_L0]; ring
      have hA0_L1 : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.A0 P) = y * eval (a ∘ lowerInitSub 1) G * c0L0 := by
        rw [hb.A0_decomp, hA010]
        simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, Function.comp,
          show lowerInitSub 1 w23SubB = w0V from by decide, show lowerInitSub 1 (w3Sub 1) = e12V from by decide]
        have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
        have he12' : axy e12V = y := by dsimp only [axy]; simp
        rw [hw0', he12', hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.A001_dead),
          hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.A011_dead), hc1_L012 1 (Or.inr (Or.inl rfl))]; dsimp only [c0L0]; ring
      have hB1_L1 : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.B1 P) = a w0V * eval (a ∘ lowerInitSub 1) F * (1 + d1L1 * y) := by
        rw [hb.B1_decomp, hB101]
        simp only [map_add, map_mul, map_zero, eval_X, mul_zero, add_zero, Function.comp,
          show lowerInitSub 1 w23SubB = w0V from by decide, show lowerInitSub 1 (w3Sub 1) = e12V from by decide]
        have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
        have he12' : axy e12V = y := by dsimp only [axy]; simp
        rw [hw0', he12', hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.B110_dead),
          hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.B111_dead), hd1_L12 1 (Or.inl rfl)]; ring
      have hZ2_xy : lowerZ P id axy 2 = x * ((-a w0V * eval (a ∘ lowerInitSub 2) F) * (1 + d1L1 * y)) / eval f D2xy := by
        have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
        have he02' : axy e02V = x := by dsimp only [axy]; simp [update_of_ne (by decide : e02V ≠ e12V)]
        have he12' : axy e12V = y := by dsimp only [axy]; simp
        have hB2 : eval axy (lowerB4 (polyFn P) 2) = x * a w0V * eval (a ∘ lowerInitSub 2) F * (1 + d1L1 * y) := by
          rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hb.B_eq, hb.B1_decomp, hB101]
          simp only [map_add, map_mul, map_zero, eval_X, mul_zero, add_zero, Function.comp,
            show lowerInitSub 2 (w3Sub 0) = e02V from by decide, show lowerInitSub 2 w23SubB = w0V from by decide,
            show lowerInitSub 2 (w3Sub 1) = e12V from by decide, hw0', he02', he12']
          rw [hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead hb.B110_dead),
            hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead hb.B111_dead), hd1_L12 2 (Or.inr rfl)]; ring
        have hA2 : eval axy (lowerA4 (polyFn P) 2) = eval f D2xy := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, hb.A_eq, hb.A0_decomp, hb.A1_decomp, hA010]
          simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, Function.comp,
            show lowerInitSub 2 (w3Sub 0) = e02V from by decide, show lowerInitSub 2 w23SubB = w0V from by decide,
            show lowerInitSub 2 (w3Sub 1) = e12V from by decide, hw0', he02', he12']
          rw [hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead hb.A001_dead),
            hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead hb.A011_dead),
            hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead (A1_sub_dead hb).1),
            hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead (A1_sub_dead hb).2.1),
            hind.2.2 2 (Or.inr (Or.inr rfl)) (vars_subset_S12_of_dead (A1_sub_dead hb).2.2), hc1_L012 2 (Or.inr (Or.inr rfl))]
          simp only [D2xy, A1L2p, map_add, map_mul, eval_X, eval_C]; dsimp only [c0L0, x, y]; ring
        unfold lowerZ; simp only [Function.comp_id, hB2, hA2]; ring
      have hU3_w03 : upperProf P axy 3 w03SubB = y := by
        rw [upperProf_eq_of_lt_eq P axy 3 w03SubB e12V (by decide) (by decide)]; simp [axy]
      have hU3_w13 : upperProf P axy 3 w13SubB = x := by
        rw [upperProf_eq_of_lt_eq P axy 3 w13SubB e02V (by decide) (by decide)]
        dsimp only [axy]; simp [update_of_ne (by decide : e02V ≠ e12V)]
      have hU3_y2 : upperProf P axy 3 (w3Sub 2) = lowerZ P id axy 2 := by
        rw [← show upSlot 3 2 = w3Sub 2 by decide]; exact upperProf_upSlot P axy (by decide : (2 : Fin 5) ≠ 3)
      have hqU3_0 : eval (upperProf P axy 3) (rename (shiftS3 0) q) = eval (upperProf P a 3) q := by
        have hn := hsh0_no q hqS; rw [hind.2.1 (hshS12 0 hqS) hn.1 hn.2.1 hn.2.2, rename_shiftS3_zero]
      have hpU3_0 : eval (upperProf P axy 3) (rename (shiftS3 0) p) = eval (upperProf P a 3) p := by
        have hn := hsh0_no p hpS; rw [hind.2.1 (hshS12 0 hpS) hn.1 hn.2.1 hn.2.2, rename_shiftS3_zero]
      have hqU3_1 : eval (upperProf P axy 3) (rename (shiftS3 1) q) = eval f Q1y := by
        have hn0 := hsh_no3 1 hq0S hq0_no3; have hn1 := hsh_no3 1 hq1S hq1_no3
        rw [hq_eq, map_add, map_mul, rename_X, show shiftS3 1 (w1Sub 3) = w03SubB from by decide,
          map_add, map_mul, eval_X, hU3_w03, hind.2.1 (hshS12 1 hq0S) hn0.1 hn0.2.1 hn0.2.2,
          hind.2.1 (hshS12 1 hq1S) hn1.1 hn1.2.1 hn1.2.2]; simp [Q1y, y]
      have hpU3_1 : eval (upperProf P axy 3) (rename (shiftS3 1) p) = eval f P1y := by
        have hn0 := hsh_no3 1 hp0S hp0_no3; have hn1 := hsh_no3 1 hp1S hp1_no3
        rw [hp_eq, map_add, map_mul, rename_X, show shiftS3 1 (w1Sub 3) = w03SubB from by decide,
          map_add, map_mul, eval_X, hU3_w03, hind.2.1 (hshS12 1 hp0S) hn0.1 hn0.2.1 hn0.2.2,
          hind.2.1 (hshS12 1 hp1S) hn1.1 hn1.2.1 hn1.2.2]; simp [P1y, y]
      have hqU3_2 : eval (upperProf P axy 3) (rename (shiftS3 2) q) = eval f Q2x := by
        have hn0 := hsh_no3 2 hq0S hq0_no3; have hn1 := hsh_no3 2 hq1S hq1_no3
        rw [hq_eq, map_add, map_mul, rename_X, show shiftS3 2 (w1Sub 3) = w13SubB from by decide,
          map_add, map_mul, eval_X, hU3_w13, hind.2.1 (hshS12 2 hq0S) hn0.1 hn0.2.1 hn0.2.2,
          hind.2.1 (hshS12 2 hq1S) hn1.1 hn1.2.1 hn1.2.2]; simp [Q2x, x]
      have hpU3_2 : eval (upperProf P axy 3) (rename (shiftS3 2) p) = eval f P2x := by
        have hn0 := hsh_no3 2 hp0S hp0_no3; have hn1 := hsh_no3 2 hp1S hp1_no3
        rw [hp_eq, map_add, map_mul, rename_X, show shiftS3 2 (w1Sub 3) = w13SubB from by decide,
          map_add, map_mul, eval_X, hU3_w13, hind.2.1 (hshS12 2 hp0S) hn0.1 hn0.2.1 hn0.2.2,
          hind.2.1 (hshS12 2 hp1S) hn1.1 hn1.2.1 hn1.2.2]; simp [P2x, x]
      have hqU3_3 : eval (upperProf P axy 3) (rename (shiftS3 3) q) = eval f Q3xy / eval f D2xy := by
        have hn0 := hsh_no3 3 hq0S hq0_no3; have hn1 := hsh_no3 3 hq1S hq1_no3
        rw [hq_eq, map_add, map_mul, rename_X, show shiftS3 3 (w1Sub 3) = w3Sub 2 from by decide,
          map_add, map_mul, eval_X, hU3_y2, hind.2.1 (hshS12 3 hq0S) hn0.1 hn0.2.1 hn0.2.2,
          hind.2.1 (hshS12 3 hq1S) hn1.1 hn1.2.1 hn1.2.2, hZ2_xy]
        simp only [Q3xy, Z2n, L1y, map_add, map_mul, map_one, eval_X, eval_C]; dsimp only [x, y]
        field_simp [hD2nz]
      have hpU3_3 : eval (upperProf P axy 3) (rename (shiftS3 3) p) = eval f P3xy / eval f D2xy := by
        have hn0 := hsh_no3 3 hp0S hp0_no3; have hn1 := hsh_no3 3 hp1S hp1_no3
        rw [hp_eq, map_add, map_mul, rename_X, show shiftS3 3 (w1Sub 3) = w3Sub 2 from by decide,
          map_add, map_mul, eval_X, hU3_y2, hind.2.1 (hshS12 3 hp0S) hn0.1 hn0.2.1 hn0.2.2,
          hind.2.1 (hshS12 3 hp1S) hn1.1 hn1.2.1 hn1.2.2, hZ2_xy]
        simp only [P3xy, Z2n, L1y, map_add, map_mul, map_one, eval_X, eval_C]; dsimp only [x, y]
        field_simp [hD2nz]
      have hA234_xy : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval axy (lowerA4 (polyFn P) m) ≠ 0 := fun m h0 h1 ↦ by
        rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl h0
        · exact absurd rfl h1
        · exact hA2xy
        · dsimp only [axy]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 3 (by decide : e12V.1 3 = true),
            comp_update_lower_of_bit_true 3 (by decide : e02V.1 3 = true), ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact haA 3
        · dsimp only [axy]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e12V.1 4 = true),
            comp_update_lower_of_bit_true 4 (by decide : e02V.1 4 = true), ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact haA 4
      have hG3xy : eval (upperProf P axy 3) G ≠ 0 := by
        have hA_other : ∀ k : Fin 5, k ≠ 3 → eval axy (lowerA4 (polyFn P) k) ≠ 0 := fun k hk ↦ by
          rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) k with rfl | rfl | rfl | rfl | rfl
          · exact hA0xy
          · exact hA1xy
          · exact hA234_xy 2 (by decide) (by decide)
          · exact absurd rfl hk
          · exact hA234_xy 4 (by decide) (by decide)
        rw [eval_clearedUpperEval 3 hb.A001_deg axy hA_other] at hclG3xy
        exact right_ne_zero_of_mul hclG3xy
      have h4 := step4_mB_e01_4 hb hB101 hA010 hpS hqS hq_a11 hq1_b11 hq2_A101 hq3_A110 hq_A111 3 (Or.inl rfl) axy
        hA234_xy (by rw [hA0_L0]; exact mul_ne_zero (mul_ne_zero hx0 hGL0) hc0L0_ne)
        (by rw [hA0_L1]; exact mul_ne_zero (mul_ne_zero hy0 hGL1) hc0L0_ne)
        (by rw [hB1_L0]; exact mul_ne_zero (mul_ne_zero hw0 hFL0) hL0x)
        (by rw [hB1_L1]; exact mul_ne_zero (mul_ne_zero hw0 hFL1) hL1y)
        (by rw [hind.1 (vars_subset_S12_of_dead hb.B110_dead)]; exact hF2)
        (by rw [hind.1 (vars_subset_S12_of_dead hb.A001_dead)]; exact hG2)
        hG3xy (fun k ↦ by rw [hind.1 (hshS12 k hqS)]; exact hqU2 k)
        (fun k ↦ by
          rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) k with rfl | rfl | rfl | rfl
          · rw [hqU3_0]; exact hq0U3
          · rw [hqU3_1]; exact hQ1nz
          · rw [hqU3_2]; exact hQ2nz
          · rw [hqU3_3]; exact div_ne_zero hQ3nz hD2nz)
      dsimp only at h4
      have hc0_xy : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.B1 P) / eval (axy ∘ lowerInitSub 0) (AllZeroHyp.A0 P) =
          c0n * (1 + d1L0 * x) / x := by
        rw [hB1_L0, hA0_L0]; dsimp only [c0n, x]; field_simp [hx0, hGL0, hc0L0_ne]
      have hc1_xy : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (axy ∘ lowerInitSub 1) (AllZeroHyp.A0 P) =
          c1n * (1 + d1L1 * y) / y := by
        rw [hB1_L1, hA0_L1]; dsimp only [c1n, y]; field_simp [hy0, hGL1, hc0L0_ne]
      have hg2_eq (k : Fin 4) :
          eval (upperProf P a 2) (rename (shiftS3 k) p) / eval (upperProf P a 2) (rename (shiftS3 k) q) = g2 k := rfl
      have hg30_eq : eval (upperProf P a 3) p / eval (upperProf P a 3) q = g30 := rfl
      rw [hc0_xy, hc1_xy, hind.1 (vars_subset_S12_of_dead hb.A001_dead),
        hind.1 (vars_subset_S12_of_dead hb.B110_dead),
        hind.1 (hshS12 0 hpS), hind.1 (hshS12 0 hqS), hind.1 (hshS12 1 hpS), hind.1 (hshS12 1 hqS),
        hind.1 (hshS12 2 hpS), hind.1 (hshS12 2 hqS), hind.1 (hshS12 3 hpS), hind.1 (hshS12 3 hqS),
        hg2_eq 0, hg2_eq 1, hg2_eq 2, hg2_eq 3,
        hpU3_0, hqU3_0, hg30_eq, hpU3_1, hqU3_1, hpU3_2, hqU3_2, hpU3_3, hqU3_3] at h4
      simp only [Poly3, L0x, L1y, map_sub, map_add, map_mul, map_pow, map_one, eval_X, eval_C]
      dsimp only [F, G, x, y] at h4 ⊢
      exact field_clear_mB_kill (f 0) (f 1) d1L0 d1L1 c0n c1n _ _ (eval f D2xy)
        (g2 0) (g2 1) (g2 2) (g2 3) g30 (eval f P1y) (eval f Q1y) (eval f P2x) (eval f Q2x)
        (eval f P3xy) (eval f Q3xy) hx0 hy0 hQ1nz hQ2nz hQ3nz hD2nz h4
    -- Evaluate `Poly3` at `x = 0`: `eval ![0, y] Poly3 = y^2 * Py.eval y = 0` → `Py.eval 0 = 0`!
    let Q1p : Polynomial K :=
      Polynomial.C (eval (upperProf P a 3) (rename (shiftS3 1) q0)) +
      Polynomial.C (eval (upperProf P a 3) (rename (shiftS3 1) q1)) * Polynomial.X
    let Py : Polynomial K := Q1p * Polynomial.C (eval (a ∘ lowerInitSub 2) G * c0L0 * c0n) *
      (Polynomial.C (-(eval (upperProf P a 2) G * c1n * eval (upperProf P a 3) (rename (shiftS3 3) q0) *
          (g2 2 * eval (upperProf P a 3) (rename (shiftS3 2) q0) - eval (upperProf P a 3) (rename (shiftS3 2) p0)))) *
        (1 + Polynomial.C d1L1 * Polynomial.X) +
       Polynomial.C (eval (upperProf P a 2) F * eval (upperProf P a 3) (rename (shiftS3 2) q0) *
          (g2 3 * eval (upperProf P a 3) (rename (shiftS3 3) q0) - eval (upperProf P a 3) (rename (shiftS3 3) p0))) *
        Polynomial.X)
    have hPy0 : Py = 0 := poly_eq_zero_of_eval_zero_outside Py Polynomial.X Polynomial.X_ne_zero fun y hy ↦ by
      have hy0 : y ≠ 0 := by simpa using hy
      have h0 := congrArg (MvPolynomial.eval ![0, y]) hPoly3_zero
      simp only [Poly3, L0x, L1y, D2xy, Q1y, Q2x, P2x, Q3xy, P3xy, map_zero, map_sub, map_add, map_mul, map_pow,
        map_one, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0
      have hfac : y ^ 2 * Py.eval y = 0 := by
        simp only [Py, Q1p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_C, Polynomial.eval_X]; linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hy0)
    have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hPy0
    simp only [Py, Q1p, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, mul_one] at h0
    have hcoeff_ne : eval (upperProf P a 3) (rename (shiftS3 1) q0) * (eval (a ∘ lowerInitSub 2) G * c0L0 * c0n) *
        (-(eval (upperProf P a 2) G * c1n * eval (upperProf P a 3) (rename (shiftS3 3) q0))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hq1U3 (mul_ne_zero (mul_ne_zero hGL2 hc0L0_ne) hc0n_ne))
        (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hG2 hc1n_ne) hq3U3))
    have hfac : (eval (upperProf P a 3) (rename (shiftS3 1) q0) * (eval (a ∘ lowerInitSub 2) G * c0L0 * c0n) *
        (-(eval (upperProf P a 2) G * c1n * eval (upperProf P a 3) (rename (shiftS3 3) q0)))) *
        (g2 2 * eval (upperProf P a 3) (rename (shiftS3 2) q0) - eval (upperProf P a 3) (rename (shiftS3 2) p0)) = 0 := by
      linear_combination h0
    have hg2_eq := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcoeff_ne)
    rw [map_sub, map_mul, map_mul,
      ← eval_upperProf_eq_rename_directInit (P := P) 2 a (directInit_lt_shift2 hpS 2 (Or.inl rfl)),
      ← eval_upperProf_eq_rename_directInit (P := P) 2 a (directInit_lt_shift2 hqS 2 (Or.inl rfl)),
      ← eval_upperProf_eq_rename_directInit (P := P) 3 a (directInit_lt_shift2 hp0S 3 (Or.inr (Or.inl rfl))),
      ← eval_upperProf_eq_rename_directInit (P := P) 3 a (directInit_lt_shift2 hq0S 3 (Or.inr (Or.inl rfl)))]
    have hq2_ne := hqU2 2
    dsimp only [g2] at hg2_eq; field_simp [hq2_ne] at hg2_eq; exact sub_eq_zero.mpr hg2_eq
  -- Apply `pderiv (directInit 2 (shiftS3 2 v))` for `v ∈ {bSubB, w1Sub 3}` (bit 3 = false!) to kill `bSubB, w1Sub 3`!
  have hkill_v (v : NonTop4) (hvS : v ∈ S3) (hbit3 : (directInit 2 (shiftS3 2 v)).1 3 = false) :
      v ∉ p.vars ∧ v ∉ q.vars := by
    have hlt2_p := directInit_lt_shift2 hpS 2 (Or.inl rfl)
    have hlt2_q := directInit_lt_shift2 hqS 2 (Or.inl rfl)
    have hlt3_p0 := directInit_lt_shift2 hp0S 3 (Or.inr (Or.inl rfl))
    have hlt3_q0 := directInit_lt_shift2 hq0S 3 (Or.inr (Or.inl rfl))
    have hv_lt : Cube.weight (Fin.insertNth 2 true (shiftS3 2 v).1) < 4 := by
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hvS
      rcases hvS with rfl | rfl | rfl <;> decide
    have hnot_p0 : directInit 2 (shiftS3 2 v) ∉ (rename (directInit 3) (rename (shiftS3 2) p0)).vars :=
      notMem_vars_rename_directInit_of_bit_false 3 hlt3_p0 hbit3
    have hnot_q0 : directInit 2 (shiftS3 2 v) ∉ (rename (directInit 3) (rename (shiftS3 2) q0)).vars :=
      notMem_vars_rename_directInit_of_bit_false 3 hlt3_q0 hbit3
    have hdp := congrArg (pderiv (directInit 2 (shiftS3 2 v))) hU2_eq_U3
    rw [Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars hnot_q0,
      pderiv_eq_zero_of_notMem_vars hnot_p0,
      pderiv_rename_directInit 2 hlt2_p hv_lt, pderiv_rename_directInit 2 hlt2_q hv_lt] at hdp
    simp only [smul_eq_mul, mul_zero, add_zero] at hdp
    have hfac : rename (directInit 3) (rename (shiftS3 2) q0) *
        rename (directInit 2) (pairWronskian (rename (shiftS3 2) p) (rename (shiftS3 2) q) (shiftS3 2 v)) = 0 := by
      unfold pairWronskian; simp only [map_sub, map_mul]
      linear_combination rename (directInit 2) (rename (shiftS3 2) q) * hdp -
        rename (directInit 2) (pderiv (shiftS3 2 v) (rename (shiftS3 2) q)) * hU2_eq_U3
    have hq0_sh2_ne : rename (directInit 3) (rename (shiftS3 2) q0) ≠ 0 :=
      rename_directInit_ne_zero 3 hlt3_q0 (rename_shiftS3_ne_zero 2 hq0S hq0_ne)
    have hwr_ren := (mul_eq_zero.mp hfac).resolve_left hq0_sh2_ne
    have hwr_eq : pairWronskian (rename (shiftS3 2) p) (rename (shiftS3 2) q) (shiftS3 2 v) =
        rename (shiftS3 2) (pairWronskian p q v) := by
      unfold pairWronskian
      rw [pderiv_rename_shiftS3 2 hpS hvS (hpd v), pderiv_rename_shiftS3 2 hqS hvS (hqd v), map_sub, map_mul, map_mul]
    rw [hwr_eq] at hwr_ren
    have hwrS : (pairWronskian p q v).vars ⊆ S3 := fun w hw ↦ by
      rcases Finset.mem_union.mp (vars_sub_subset _ hw) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h3 | h4
        · exact hpS (vars_pderiv_sub _ _ h3)
        · exact hqS h4
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
        · exact hpS h3
        · exact hqS (vars_pderiv_sub _ _ h4)
    have hwr : pairWronskian p q v = 0 := by
      by_contra hne
      exact rename_directInit_ne_zero 2 (directInit_lt_shift2 hwrS 2 (Or.inl rfl))
        (rename_shiftS3_ne_zero 2 hwrS hne) hwr_ren
    exact notMem_vars_of_coprime_pairWronskian_zero hpd hqd hqne hcop hwr
  exact ⟨hkill_v bSubB (by decide) (by decide), hkill_v (w1Sub 3) (by decide) (by decide)⟩

set_option maxHeartbeats 800000 in
/-- **Step 4, Case `mB` Constancy (`§7.2.2`):** Proves `∃ d : K, p = C d * q` from `r = 3, 4`. -/
private theorem step4_mB_const_d [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hB101 : B101 P = 0) (hA010 : A010 P = 0) (hFne : B110 P ≠ 0) (hGne : A001 P ≠ 0)
    {p q : MvPolynomial NonTop4 K} (hpd : ∀ v, p.degreeOf v ≤ 1) (hqd : ∀ v, q.degreeOf v ≤ 1)
    (hqne : q ≠ 0) (hpS : p.vars ⊆ S3) (hqS : q.vars ⊆ S3) (hcop : ∀ d : MvPolynomial NonTop4 K, d ∣ p → d ∣ q → IsUnit d)
    (hq_a11 : q * AllZeroHyp.A011 P = p * A001 P)
    (hq1_b11 : rename (shiftS3 1) q * AllZeroHyp.B111 P = rename (shiftS3 1) p * B110 P)
    (hq2_A101 : rename (shiftS3 2) q * AllZeroHyp.A101 P = rename (shiftS3 2) p * A001 P)
    (hq3_A110 : rename (shiftS3 3) q * AllZeroHyp.A110 P = rename (shiftS3 3) p * B110 P)
    (hq_A111 : q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q * AllZeroHyp.A111 P =
      q * rename (shiftS3 2) q * rename (shiftS3 1) p * rename (shiftS3 3) p * B110 P +
      rename (shiftS3 1) q * rename (shiftS3 3) q * p * rename (shiftS3 2) p * A001 P) :
    ∃ d : K, p = C d * q := by
  have hMA := hb.cand.multiAffine
  set F := B110 P; set G := A001 P
  have hq0_ne := step4_mB_q0_ne hb hB101 hA010 hFne hGne hpd hqd hqne hpS hqS hcop hq_a11 hq1_b11 hq2_A101 hq3_A110 hq_A111
  obtain ⟨hb_not, hu3_not⟩ :=
    step4_mB_kill_bu3 hb hB101 hA010 hFne hGne hpd hqd hqne hpS hqS hcop hq0_ne hq_a11 hq1_b11 hq2_A101 hq3_A110 hq_A111
  have hS1_sub {R : MvPolynomial NonTop4 K} (hRS : R.vars ⊆ S3) (hb0 : bSubB ∉ R.vars) (hu30 : w1Sub 3 ∉ R.vars) :
      R.vars ⊆ ({w1Sub 2} : Finset NonTop4) := fun v hv ↦ by
    have h1 := hRS hv; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
    rcases h1 with rfl | rfl | rfl
    · exact absurd hv hb0
    · rfl
    · exact absurd hv hu30
  have hp_u2 := hS1_sub hpS hb_not.1 hu3_not.1
  have hq_u2 := hS1_sub hqS hb_not.2 hu3_not.2
  have hshS12 (k : Fin 4) {R : MvPolynomial NonTop4 K} (hRS : R.vars ⊆ S3) : (rename (shiftS3 k) R).vars ⊆ S12 :=
    fun v hv ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename (shiftS3 k) R hv)
      have hwS := hRS hw; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hwS
      fin_cases k <;> rcases hwS with rfl | rfl | rfl <;> decide
  have hU4_indep_xy (a : InitialData 4 K) (x y : K) (k : Fin 4) {R : MvPolynomial NonTop4 K}
      (hRu2 : R.vars ⊆ ({w1Sub 2} : Finset NonTop4)) :
      eval (upperProf P (update (update a e02V x) e12V y) 4) (rename (shiftS3 k) R) =
      eval (upperProf P a 4) (rename (shiftS3 k) R) := by
    have hstep (e : InitialVertex 4) (he : e = e02V ∨ e = e12V) (b : InitialData 4 K) (t : K) :
        eval (upperProf P (update b e t) 4) (rename (shiftS3 k) R) = eval (upperProf P b 4) (rename (shiftS3 k) R) := by
      refine eval_congr_vars fun v hv ↦ ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename (shiftS3 k) R hv)
      have hw2 : w = w1Sub 2 := Finset.mem_singleton.mp (hRu2 hw); subst hw2
      refine upperProf_update_of_avoid hMA (fun hw' h' ↦ ?_) (fun hw' ↦ ?_) b t
      · have hv' : Fin.insertNth 4 true (shiftS3 k (w1Sub 2)).1 = e.1 := congrArg Subtype.val h'
        rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) k with rfl | rfl | rfl | rfl <;>
          rcases he with rfl | rfl <;> exact absurd hv' (by decide)
      · rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) k with rfl | rfl | rfl | rfl
        · exact absurd (by decide : Cube.weight (Fin.insertNth 4 true (shiftS3 0 (w1Sub 2)).1) < 4) hw'
        · exact absurd (by decide : Cube.weight (Fin.insertNth 4 true (shiftS3 1 (w1Sub 2)).1) < 4) hw'
        · exact absurd (by decide : Cube.weight (Fin.insertNth 4 true (shiftS3 2 (w1Sub 2)).1) < 4) hw'
        · have hm : missCoord (Fin.insertNth 4 true (shiftS3 3 (w1Sub 2)).1) = 3 := by decide
          rw [hm]; rcases he with rfl | rfl <;> decide
    rw [hstep e12V (Or.inr rfl), hstep e02V (Or.inl rfl)]
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hb.cand)
  have hGA_ne : rename (lowerInitSub 0) G + X w0V * rename (lowerInitSub 0) (AllZeroHyp.A011 P) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (evalZeroVar w0V) h0
    dsimp only [G] at h1
    simp only [map_zero, map_add, map_mul, evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 0 w23SubB = w0V) hb.A001_dead.2.2] at h1
    exact rename_lowerInitSub_ne_zero 0 hGne h1
  -- From `(mB-e01-4)` at `r = 4`, prove `c₂(U₂) = c₂(U₄)` → kill `w1Sub 2`!
  have hU2_eq_U4 :
      rename (directInit 2) (rename (shiftS3 2) p) * rename (directInit 4) (rename (shiftS3 2) q) =
      rename (directInit 2) (rename (shiftS3 2) q) * rename (directInit 4) (rename (shiftS3 2) p) := by
    let G_op4 : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, lowerA4 (polyFn P) m) * X w0V *
      rename (lowerInitSub 0) F * rename (lowerInitSub 1) F *
      rename (lowerInitSub 0) G * rename (lowerInitSub 1) G *
      (rename (lowerInitSub 0) G + X w0V * rename (lowerInitSub 0) (AllZeroHyp.A011 P)) *
      rename (lowerInitSub 0) q * rename (lowerInitSub 0) (rename (shiftS3 1) q) *
      rename (lowerInitSub 1) (rename (shiftS3 1) q) *
      clearedUpperEval P 2 F * clearedUpperEval P 2 G * clearedUpperEval P 4 G *
      (∏ k : Fin 4, clearedUpperEval P 2 (rename (shiftS3 k) q)) *
      (∏ k : Fin 4, clearedUpperEval P 4 (rename (shiftS3 k) q))
    have hG_op4_ne : G_op4 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (X_ne_zero _))
      (rename_lowerInitSub_ne_zero 0 hFne)) (rename_lowerInitSub_ne_zero 1 hFne))
      (rename_lowerInitSub_ne_zero 0 hGne)) (rename_lowerInitSub_ne_zero 1 hGne)) hGA_ne)
      (rename_lowerInitSub_ne_zero 0 hqne))
      (rename_lowerInitSub_ne_zero 0 (rename_shiftS3_ne_zero 1 hqS hqne)))
      (rename_lowerInitSub_ne_zero 1 (rename_shiftS3_ne_zero 1 hqS hqne)))
      (clearedUpperEval_ne_zero hb.cand 2 hb.B110_deg hFne)) (clearedUpperEval_ne_zero hb.cand 2 hb.A001_deg hGne))
      (clearedUpperEval_ne_zero hb.cand 4 hb.A001_deg hGne))
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ clearedUpperEval_ne_zero hb.cand 2 (deg_le_one_rename_shiftS3 k hqd hqS) (rename_shiftS3_ne_zero k hqS hqne)))
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ clearedUpperEval_ne_zero hb.cand 4 (deg_le_one_rename_shiftS3 k hqd hqS) (rename_shiftS3_ne_zero k hqS hqne))
    apply sub_eq_zero.mp; refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_op4_ne fun a ha ↦ ?_
    simp only [G_op4, map_mul, map_add, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haA', hw0⟩, hFL0⟩, hFL1⟩, hGL0⟩, hGL1⟩, hGA0⟩,
      hq0L0⟩, hq1L0⟩, hq1L1⟩, hclF2⟩, hclG2⟩, hclG4⟩, hclqU2⟩, hclqU4⟩ := ha
    rw [← eval_rename] at hq1L0 hq1L1
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp haA') m (Finset.mem_univ m)
    rw [eval_clearedUpperEval 2 hb.B110_deg a (fun k _ ↦ haA k)] at hclF2
    rw [eval_clearedUpperEval 2 hb.A001_deg a (fun k _ ↦ haA k)] at hclG2
    have hF2 := right_ne_zero_of_mul hclF2; have hG2 := right_ne_zero_of_mul hclG2
    have hqU2 : ∀ k : Fin 4, eval (upperProf P a 2) (rename (shiftS3 k) q) ≠ 0 := fun k ↦ by
      have hk := (Finset.prod_ne_zero_iff.mp hclqU2) k (Finset.mem_univ k)
      rw [eval_clearedUpperEval 2 (deg_le_one_rename_shiftS3 k hqd hqS) a (fun j _ ↦ haA j)] at hk
      exact right_ne_zero_of_mul hk
    have hqU4 : ∀ k : Fin 4, eval (upperProf P a 4) (rename (shiftS3 k) q) ≠ 0 := fun k ↦ by
      have hk := (Finset.prod_ne_zero_iff.mp hclqU4) k (Finset.mem_univ k)
      rw [eval_clearedUpperEval 4 (deg_le_one_rename_shiftS3 k hqd hqS) a (fun j _ ↦ haA j)] at hk
      exact right_ne_zero_of_mul hk
    let c1L0 := eval (a ∘ lowerInitSub 0) p / eval (a ∘ lowerInitSub 0) q
    have hc1_L01 (m : Fin 5) (hm : m = 0 ∨ m = 1) :
        eval (a ∘ lowerInitSub m) (AllZeroHyp.A011 P) = c1L0 * eval (a ∘ lowerInitSub m) G := by
      have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub m)) hq_a11
      simp only [map_mul] at h1
      rcases hm with rfl | rfl
      · dsimp only [c1L0]; field_simp [hq0L0]; linear_combination h1
      · rw [(eval_L012_eq_of_S3 hqS a).2, ← (eval_L012_eq_of_S3 hqS a).1,
          (eval_L012_eq_of_S3 hpS a).2, ← (eval_L012_eq_of_S3 hpS a).1] at h1
        dsimp only [c1L0]; field_simp [hq0L0]; linear_combination h1
    let d1L0 := eval (a ∘ lowerInitSub 0) (rename (shiftS3 1) p) / eval (a ∘ lowerInitSub 0) (rename (shiftS3 1) q)
    let d1L1 := eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) p) / eval (a ∘ lowerInitSub 1) (rename (shiftS3 1) q)
    have hd1_L0 : eval (a ∘ lowerInitSub 0) (AllZeroHyp.B111 P) = d1L0 * eval (a ∘ lowerInitSub 0) F := by
      have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 0)) hq1_b11
      simp only [map_mul] at h1; dsimp only [d1L0]; field_simp [hq1L0]; linear_combination h1
    have hd1_L1 : eval (a ∘ lowerInitSub 1) (AllZeroHyp.B111 P) = d1L1 * eval (a ∘ lowerInitSub 1) F := by
      have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 1)) hq1_b11
      simp only [map_mul] at h1; dsimp only [d1L1]; field_simp [hq1L1]; linear_combination h1
    let c0L0 := 1 + a w0V * c1L0
    have hc0L0_ne : c0L0 ≠ 0 := fun h0 ↦ by
      apply hGA0; rw [hc1_L01 0 (Or.inl rfl)]; dsimp only [c0L0] at h0; linear_combination eval (a ∘ lowerInitSub 0) G * h0
    let c0n := a w0V * eval (a ∘ lowerInitSub 0) F / (eval (a ∘ lowerInitSub 0) G * c0L0)
    let c1n := a w0V * eval (a ∘ lowerInitSub 1) F / (eval (a ∘ lowerInitSub 1) G * c0L0)
    have hc0n_ne : c0n ≠ 0 := div_ne_zero (mul_ne_zero hw0 hFL0) (mul_ne_zero hGL0 hc0L0_ne)
    have hc1n_ne : c1n ≠ 0 := div_ne_zero (mul_ne_zero hw0 hFL1) (mul_ne_zero hGL1 hc0L0_ne)
    let gU : Fin 5 → Fin 4 → K := fun s k ↦ eval (upperProf P a s) (rename (shiftS3 k) p) / eval (upperProf P a s) (rename (shiftS3 k) q)
    let L0x : MvPolynomial (Fin 2) K := 1 + C d1L0 * X 0
    let L1y : MvPolynomial (Fin 2) K := 1 + C d1L1 * X 1
    let Poly4 : MvPolynomial (Fin 2) K :=
      X 0 * X 1 * (C (eval (upperProf P a 2) G * c1n * (gU 2 0 - gU 4 0)) * L1y) +
      X 0 * (C (eval (upperProf P a 2) G * c1n ^ 2 * (gU 2 1 - gU 4 1)) * L1y ^ 2) -
      X 1 * (C (eval (upperProf P a 2) G * c0n * c1n * (gU 2 2 - gU 4 2)) * L0x * L1y) +
      X 1 ^ 2 * (C (eval (upperProf P a 2) F * c0n * (gU 2 3 - gU 4 3)) * L0x)
    let G2 : MvPolynomial (Fin 2) K :=
      X 0 * X 1 * L0x * L1y * emb2XY a (lowerA4 (polyFn P) 0) * emb2XY a (lowerA4 (polyFn P) 1) *
      emb2XY a (lowerA4 (polyFn P) 2) * emb2XY a (clearedUpperEval P 4 G)
    have hG2_ne : G2 ≠ 0 := by
      have hne0 (R : MvPolynomial (Fin 2) K) (h : eval (fun _ ↦ 0) R ≠ 0) : R ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (hne0 L0x (by simp [L0x]))) (hne0 L1y (by simp [L1y])))
        (emb2XY_ne_zero a (haA 0))) (emb2XY_ne_zero a (haA 1))) (emb2XY_ne_zero a (haA 2)))
        (emb2XY_ne_zero a hclG4)
    have hPoly4_zero : Poly4 = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG2_ne fun f hf ↦ by
      simp only [G2, L0x, L1y, map_mul, map_add, map_one, eval_X, eval_C, eval_emb2XY, mul_ne_zero_iff] at hf
      obtain ⟨⟨⟨⟨⟨⟨⟨hx0, hy0⟩, hL0x⟩, hL1y⟩, hA0xy⟩, hA1xy⟩, hA2xy⟩, hclG4xy⟩ := hf
      set x := f 0; set y := f 1; set axy := update (update a e02V x) e12V y
      have hind := step4_xy_indep hMA a x y
      have hA0_L0 : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.A0 P) = x * eval (a ∘ lowerInitSub 0) G * c0L0 := by
        rw [hb.A0_decomp, hA010]
        simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, Function.comp,
          show lowerInitSub 0 w23SubB = w0V from by decide, show lowerInitSub 0 (w3Sub 1) = e02V from by decide]
        have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
        have he02' : axy e02V = x := by dsimp only [axy]; simp [update_of_ne (by decide : e02V ≠ e12V)]
        rw [hw0', he02', hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.A001_dead),
          hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.A011_dead), hc1_L01 0 (Or.inl rfl)]; dsimp only [c0L0]; ring
      have hB1_L0 : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.B1 P) = a w0V * eval (a ∘ lowerInitSub 0) F * (1 + d1L0 * x) := by
        rw [hb.B1_decomp, hB101]
        simp only [map_add, map_mul, map_zero, eval_X, mul_zero, add_zero, Function.comp,
          show lowerInitSub 0 w23SubB = w0V from by decide, show lowerInitSub 0 (w3Sub 1) = e02V from by decide]
        have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
        have he02' : axy e02V = x := by dsimp only [axy]; simp [update_of_ne (by decide : e02V ≠ e12V)]
        rw [hw0', he02', hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.B110_dead),
          hind.2.2 0 (Or.inl rfl) (vars_subset_S12_of_dead hb.B111_dead), hd1_L0]; ring
      have hA0_L1 : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.A0 P) = y * eval (a ∘ lowerInitSub 1) G * c0L0 := by
        rw [hb.A0_decomp, hA010]
        simp only [map_add, map_mul, map_zero, eval_X, mul_zero, zero_add, Function.comp,
          show lowerInitSub 1 w23SubB = w0V from by decide, show lowerInitSub 1 (w3Sub 1) = e12V from by decide]
        have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
        have he12' : axy e12V = y := by dsimp only [axy]; simp
        rw [hw0', he12', hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.A001_dead),
          hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.A011_dead), hc1_L01 1 (Or.inr rfl)]; dsimp only [c0L0]; ring
      have hB1_L1 : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.B1 P) = a w0V * eval (a ∘ lowerInitSub 1) F * (1 + d1L1 * y) := by
        rw [hb.B1_decomp, hB101]
        simp only [map_add, map_mul, map_zero, eval_X, mul_zero, add_zero, Function.comp,
          show lowerInitSub 1 w23SubB = w0V from by decide, show lowerInitSub 1 (w3Sub 1) = e12V from by decide]
        have hw0' : axy w0V = a w0V := by dsimp only [axy]; simp [update_of_ne (by decide : w0V ≠ e12V), update_of_ne (by decide : w0V ≠ e02V)]
        have he12' : axy e12V = y := by dsimp only [axy]; simp
        rw [hw0', he12', hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.B110_dead),
          hind.2.2 1 (Or.inr (Or.inl rfl)) (vars_subset_S12_of_dead hb.B111_dead), hd1_L1]; ring
      have hA234_xy : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval axy (lowerA4 (polyFn P) m) ≠ 0 := fun m h0 h1 ↦ by
        rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl h0
        · exact absurd rfl h1
        · exact hA2xy
        · dsimp only [axy]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 3 (by decide : e12V.1 3 = true),
            comp_update_lower_of_bit_true 3 (by decide : e02V.1 3 = true), ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact haA 3
        · dsimp only [axy]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e12V.1 4 = true),
            comp_update_lower_of_bit_true 4 (by decide : e02V.1 4 = true), ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact haA 4
      have hG4xy : eval (upperProf P axy 4) G ≠ 0 := by
        have hA_other : ∀ k : Fin 5, k ≠ 4 → eval axy (lowerA4 (polyFn P) k) ≠ 0 := fun k hk ↦ by
          rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) k with rfl | rfl | rfl | rfl | rfl
          · exact hA0xy
          · exact hA1xy
          · exact hA234_xy 2 (by decide) (by decide)
          · exact hA234_xy 3 (by decide) (by decide)
          · exact absurd rfl hk
        rw [eval_clearedUpperEval 4 hb.A001_deg axy hA_other] at hclG4xy
        exact right_ne_zero_of_mul hclG4xy
      have h4 := step4_mB_e01_4 hb hB101 hA010 hpS hqS hq_a11 hq1_b11 hq2_A101 hq3_A110 hq_A111 4 (Or.inr rfl) axy
        hA234_xy (by rw [hA0_L0]; exact mul_ne_zero (mul_ne_zero hx0 hGL0) hc0L0_ne)
        (by rw [hA0_L1]; exact mul_ne_zero (mul_ne_zero hy0 hGL1) hc0L0_ne)
        (by rw [hB1_L0]; exact mul_ne_zero (mul_ne_zero hw0 hFL0) hL0x)
        (by rw [hB1_L1]; exact mul_ne_zero (mul_ne_zero hw0 hFL1) hL1y)
        (by rw [hind.1 (vars_subset_S12_of_dead hb.B110_dead)]; exact hF2)
        (by rw [hind.1 (vars_subset_S12_of_dead hb.A001_dead)]; exact hG2)
        hG4xy (fun k ↦ by rw [hind.1 (hshS12 k hqS)]; exact hqU2 k)
        (fun k ↦ by rw [hU4_indep_xy a x y k hq_u2]; exact hqU4 k)
      dsimp only at h4
      have hc0_xy : eval (axy ∘ lowerInitSub 0) (AllZeroHyp.B1 P) / eval (axy ∘ lowerInitSub 0) (AllZeroHyp.A0 P) =
          c0n * (1 + d1L0 * x) / x := by
        rw [hB1_L0, hA0_L0]; dsimp only [c0n, x]; field_simp [hx0, hGL0, hc0L0_ne]
      have hc1_xy : eval (axy ∘ lowerInitSub 1) (AllZeroHyp.B1 P) / eval (axy ∘ lowerInitSub 1) (AllZeroHyp.A0 P) =
          c1n * (1 + d1L1 * y) / y := by
        rw [hB1_L1, hA0_L1]; dsimp only [c1n, y]; field_simp [hy0, hGL1, hc0L0_ne]
      have hgU_eq (s : Fin 5) (k : Fin 4) :
          eval (upperProf P a s) (rename (shiftS3 k) p) / eval (upperProf P a s) (rename (shiftS3 k) q) = gU s k := rfl
      rw [hc0_xy, hc1_xy, hind.1 (vars_subset_S12_of_dead hb.A001_dead),
        hind.1 (vars_subset_S12_of_dead hb.B110_dead),
        hind.1 (hshS12 0 hpS), hind.1 (hshS12 0 hqS), hind.1 (hshS12 1 hpS), hind.1 (hshS12 1 hqS),
        hind.1 (hshS12 2 hpS), hind.1 (hshS12 2 hqS), hind.1 (hshS12 3 hpS), hind.1 (hshS12 3 hqS),
        hU4_indep_xy a x y 0 hp_u2, hU4_indep_xy a x y 0 hq_u2, hU4_indep_xy a x y 1 hp_u2, hU4_indep_xy a x y 1 hq_u2,
        hU4_indep_xy a x y 2 hp_u2, hU4_indep_xy a x y 2 hq_u2, hU4_indep_xy a x y 3 hp_u2, hU4_indep_xy a x y 3 hq_u2,
        hgU_eq 2 0, hgU_eq 2 1, hgU_eq 2 2, hgU_eq 2 3, hgU_eq 4 0, hgU_eq 4 1, hgU_eq 4 2, hgU_eq 4 3] at h4
      simp only [Poly4, L0x, L1y, map_sub, map_add, map_mul, map_pow, map_one, eval_X, eval_C]
      dsimp only [F, G, x, y] at h4 ⊢
      exact field_clear_mB_U2_U4 (f 0) (f 1) d1L0 d1L1 c0n c1n _ _
        (gU 2 0) (gU 2 1) (gU 2 2) (gU 2 3) (gU 4 0) (gU 4 1) (gU 4 2) (gU 4 3) hx0 hy0 h4
    let Py : Polynomial K :=
      Polynomial.C (-(eval (upperProf P a 2) G * c0n * c1n * (gU 2 2 - gU 4 2))) * (1 + Polynomial.C d1L1 * Polynomial.X) +
      Polynomial.C (eval (upperProf P a 2) F * c0n * (gU 2 3 - gU 4 3)) * Polynomial.X
    have hPy0 : Py = 0 := poly_eq_zero_of_eval_zero_outside Py Polynomial.X Polynomial.X_ne_zero fun y hy ↦ by
      have hy0 : y ≠ 0 := by simpa using hy
      have h0 := congrArg (MvPolynomial.eval ![0, y]) hPoly4_zero
      simp only [Poly4, L0x, L1y, map_zero, map_sub, map_add, map_mul, map_pow, map_one,
        eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0
      have hfac : y * Py.eval y = 0 := by
        simp only [Py, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_left hy0
    have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hPy0
    simp only [Py, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, mul_one, neg_eq_zero] at h0
    have hg2_eq : gU 2 2 = gU 4 2 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (mul_ne_zero hG2 hc0n_ne) hc1n_ne))
    rw [map_sub, map_mul, map_mul,
      ← eval_upperProf_eq_rename_directInit (P := P) 2 a (directInit_lt_shift2 hpS 2 (Or.inl rfl)),
      ← eval_upperProf_eq_rename_directInit (P := P) 2 a (directInit_lt_shift2 hqS 2 (Or.inl rfl)),
      ← eval_upperProf_eq_rename_directInit (P := P) 4 a (directInit_lt_shift2 hpS 4 (Or.inr (Or.inr rfl))),
      ← eval_upperProf_eq_rename_directInit (P := P) 4 a (directInit_lt_shift2 hqS 4 (Or.inr (Or.inr rfl)))]
    have hq2_2 := hqU2 2; have hq4_2 := hqU4 2
    dsimp only [gU] at hg2_eq; field_simp [hq2_2, hq4_2] at hg2_eq; exact sub_eq_zero.mpr hg2_eq
  -- Apply `pderiv (directInit 2 w12SubB)` (bit 4 = false!) to kill `w1Sub 2` from `p` and `q`!
  have hu2_not : w1Sub 2 ∉ p.vars ∧ w1Sub 2 ∉ q.vars := by
    have hlt2_p := directInit_lt_shift2 hpS 2 (Or.inl rfl)
    have hlt2_q := directInit_lt_shift2 hqS 2 (Or.inl rfl)
    have hlt4_p := directInit_lt_shift2 hpS 4 (Or.inr (Or.inr rfl))
    have hlt4_q := directInit_lt_shift2 hqS 4 (Or.inr (Or.inr rfl))
    have hnot_p4 : directInit 2 (shiftS3 2 (w1Sub 2)) ∉ (rename (directInit 4) (rename (shiftS3 2) p)).vars :=
      notMem_vars_rename_directInit_of_bit_false 4 hlt4_p (by decide)
    have hnot_q4 : directInit 2 (shiftS3 2 (w1Sub 2)) ∉ (rename (directInit 4) (rename (shiftS3 2) q)).vars :=
      notMem_vars_rename_directInit_of_bit_false 4 hlt4_q (by decide)
    have hdp := congrArg (pderiv (directInit 2 (shiftS3 2 (w1Sub 2)))) hU2_eq_U4
    rw [Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars hnot_q4,
      pderiv_eq_zero_of_notMem_vars hnot_p4,
      pderiv_rename_directInit 2 hlt2_p (by decide), pderiv_rename_directInit 2 hlt2_q (by decide)] at hdp
    simp only [smul_eq_mul, mul_zero, add_zero] at hdp
    have hfac : rename (directInit 4) (rename (shiftS3 2) q) *
        rename (directInit 2) (pairWronskian (rename (shiftS3 2) p) (rename (shiftS3 2) q) (shiftS3 2 (w1Sub 2))) = 0 := by
      unfold pairWronskian; simp only [map_sub, map_mul]
      linear_combination rename (directInit 2) (rename (shiftS3 2) q) * hdp -
        rename (directInit 2) (pderiv (shiftS3 2 (w1Sub 2)) (rename (shiftS3 2) q)) * hU2_eq_U4
    have hwr_ren := (mul_eq_zero.mp hfac).resolve_left
      (rename_directInit_ne_zero 4 hlt4_q (rename_shiftS3_ne_zero 2 hqS hqne))
    have hwr_eq : pairWronskian (rename (shiftS3 2) p) (rename (shiftS3 2) q) (shiftS3 2 (w1Sub 2)) =
        rename (shiftS3 2) (pairWronskian p q (w1Sub 2)) := by
      unfold pairWronskian
      rw [pderiv_rename_shiftS3 2 hpS (by decide) (hpd _), pderiv_rename_shiftS3 2 hqS (by decide) (hqd _),
        map_sub, map_mul, map_mul]
    rw [hwr_eq] at hwr_ren
    have hwrS : (pairWronskian p q (w1Sub 2)).vars ⊆ S3 := fun w hw ↦ by
      rcases Finset.mem_union.mp (vars_sub_subset _ hw) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h3 | h4
        · exact hpS (vars_pderiv_sub _ _ h3)
        · exact hqS h4
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
        · exact hpS h3
        · exact hqS (vars_pderiv_sub _ _ h4)
    have hwr : pairWronskian p q (w1Sub 2) = 0 := by
      by_contra hne
      exact rename_directInit_ne_zero 2 (directInit_lt_shift2 hwrS 2 (Or.inl rfl))
        (rename_shiftS3_ne_zero 2 hwrS hne) hwr_ren
    exact notMem_vars_of_coprime_pairWronskian_zero hpd hqd hqne hcop hwr
  have hp_empty : p.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    have h1 := hp_u2 hv; rw [Finset.mem_singleton] at h1; exact hu2_not.1 (h1 ▸ hv)
  have hq_empty : q.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    have h1 := hq_u2 hv; rw [Finset.mem_singleton] at h1; exact hu2_not.2 (h1 ▸ hv)
  have hcp := eq_C_of_vars_empty hp_empty
  have hcq := eq_C_of_vars_empty hq_empty
  have hcq_ne : q.coeff 0 ≠ 0 := fun h0 ↦ hqne (by rw [hcq, h0, map_zero])
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  have h1 : (C (p.coeff 0 / q.coeff 0) * C (q.coeff 0) : MvPolynomial NonTop4 K) = C (p.coeff 0) := by
    rw [← map_mul, div_mul_cancel₀ _ hcq_ne]
  exact hcp.trans (h1.symm.trans (congrArg (C (p.coeff 0 / q.coeff 0) * ·) hcq.symm))

/-- **Step 4, Case `mB` Kill (`§7.2`):** Completely eliminates Case `mB` (`B₁,₀₁ = A₀,₁₀ = 0`). -/
theorem step4_case_mB_kill [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P)
    (hB101 : B101 P = 0) (hA010 : A010 P = 0) (hFne : B110 P ≠ 0) (hGne : A001 P ≠ 0) :
    False := by
  obtain ⟨p, q, hpd, hqd, hqne, hpS, hqS, hcop, hq_a11, hq1_b11, hq2_A101, hq3_A110, hq_A111⟩ :=
    step4_mB_closed_form hb hB101 hA010 hFne hGne
  obtain ⟨d, hd⟩ :=
    step4_mB_const_d hb hB101 hA010 hFne hGne hpd hqd hqne hpS hqS hcop hq_a11 hq1_b11 hq2_A101 hq3_A110 hq_A111
  have ha11 : AllZeroHyp.A011 P = C d * A001 P := by
    rw [hd, mul_comm (C d), mul_assoc] at hq_a11; exact mul_left_cancel₀ hqne hq_a11
  have hb11 : AllZeroHyp.B111 P = C d * B110 P := by
    rw [hd, map_mul, rename_C, mul_comm (C d), mul_assoc] at hq1_b11
    exact mul_left_cancel₀ (rename_shiftS3_ne_zero 1 hqS hqne) hq1_b11
  have h101 : AllZeroHyp.A101 P = C d * A001 P := by
    rw [hd, map_mul, rename_C, mul_comm (C d), mul_assoc] at hq2_A101
    exact mul_left_cancel₀ (rename_shiftS3_ne_zero 2 hqS hqne) hq2_A101
  have h110 : AllZeroHyp.A110 P = C d * B110 P := by
    rw [hd, map_mul, rename_C, mul_comm (C d), mul_assoc] at hq3_A110
    exact mul_left_cancel₀ (rename_shiftS3_ne_zero 3 hqS hqne) hq3_A110
  have h111 : AllZeroHyp.A111 P = C d * C d * B110 P + C d * C d * A001 P := by
    have hqprod_ne : q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hqne (rename_shiftS3_ne_zero 1 hqS hqne))
        (rename_shiftS3_ne_zero 2 hqS hqne)) (rename_shiftS3_ne_zero 3 hqS hqne)
    rw [hd, map_mul, rename_C, map_mul, rename_C, map_mul, rename_C] at hq_A111
    have hfac : (q * rename (shiftS3 1) q * rename (shiftS3 2) q * rename (shiftS3 3) q) *
        (AllZeroHyp.A111 P - (C d * C d * B110 P + C d * C d * A001 P)) = 0 := by linear_combination hq_A111
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hqprod_ne)
  have hB_form : topBSub P = X (w3Sub 0) * X w23SubB * (1 + C d * X (w3Sub 1)) * B110 P := by
    rw [hb.B_eq, hb.B1_decomp, hB101, hb11]; ring
  have hA_form : topASub P = X (w3Sub 1) * (1 + C d * X (w3Sub 0)) * (1 + C d * X w23SubB) * A001 P + C d * topBSub P := by
    rw [hb.A_eq, hb.A0_decomp, hb.A1_decomp, hA010, ha11, h101, h110, h111, hB_form]; ring
  exact monomial_mB_const_kill hb.cand hb.hBs1 hb.B110_deg hb.A001_deg hFne hGne
    (vars_subset_S12_of_dead hb.B110_dead) (vars_subset_S12_of_dead hb.A001_dead) d hB_form hA_form

/-! ### Section 4: Final Assembly (`GapLeafBetaClassAconstBranchIIbNarrow K`) -/

/-- **Main Subcase 2B-2 Elimination:** No `BranchIIbHyp P` exists over any infinite field `K`
of arbitrary characteristic. -/
theorem branchIIb_narrow_kill [Infinite K] {P : MvPolynomial (Vertex 4) K} (hb : BranchIIbHyp P) :
    False := by
  rcases hb.monomial_cases with ⟨hB110, hA001, hB101, hA010⟩ | ⟨hB101, hA010, hB110, hA001⟩
  · exact step4_case_mA_kill hb hB110 hA001 hB101 hA010
  · exact step4_case_mB_kill hb hB101 hA010 hB110 hA001

/-- **Open Input #1 (`O1OpenAssembly.GapLeafBetaClassAconstBranchIIbNarrow K`) — PROVED!**
Pure-kernel Lean proof over every infinite field `K` of arbitrary characteristic (zero `sorry`,
zero `admit`, zero `native_decide`, zero extra axioms), stated directly without importing
`O1OpenAssembly` so `O1OpenAssembly.lean` can import this module cleanly with no cycle. -/
theorem gapLeafBetaClassAconstBranchIIbNarrow_false {K : Type*} [Field K] [Infinite K]
    (P : MvPolynomial (Vertex 4) K)
    (h : AllDegCandidate P) (_h5c : LevelInfStratum5c P)
    (_hnI1 : ¬ InRegimeI1 P) (_hn4 : ¬ VanishFourS1Blocks P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0)
    (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (_hW : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0 ∧
      evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 ∧
      evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0)
    (hA0ne : evalZeroVar (w3Sub 0) (topASub P) ≠ 0)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB100 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))) = 0)
    (hA100 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) = 0) :
    False :=
  branchIIb_narrow_kill ⟨h, hAs1, hBs1, hA0ne, hB0, hA000, hB100, hA100⟩

end BranchIIbClose

end
end IntegrableSystems.BHCC.GlobalO1LevelInf
