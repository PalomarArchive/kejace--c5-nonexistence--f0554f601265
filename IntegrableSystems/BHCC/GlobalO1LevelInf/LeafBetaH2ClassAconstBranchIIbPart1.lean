module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub1
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub2
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub3
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub4
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub5
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub6
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub7

/-!
# Leaf `(β)`, Hypothesis `H₂`, Class `(A-const)`: Branch `(II'b)` Kill & Complete Branch `(II')` Closure

Pure-kernel elimination of **Branch `(II'b)`** inside `GapLeafBetaClassAconstNarrow K`
(`A|_{S₁} ≠ 0`, `B|_{S₁} = 0`, `B|_{y₀ = 0} = 0`, `A|_{y₀ = 0} ≠ 0`, i.e., `c' = 0`)
over **every infinite field `K` of arbitrary characteristic**, combined with `not_branchIIa_const`
to 100% close **Branch `(II')`** (`not_branchII_const`):

1. **Section 1 (`ratio_const_of_equal_upper1_234` & `not_B1_proportional_A0`):**
   - `U₁`-anchored twin of `ratio_const_of_equal_upper0_234` (`r₀ = 1`, `r ∈ {2, 3, 4}`).
   - Eliminates `B₁ = C k * A₀` (`k ≠ 0`) across all `(w₂₃, y₁)` subcases (including `A₀,₀₀ = 0 ∧ A₀,₀₁ = C k * A₀,₁₀` via `U₀` vs `U₂` at `s = a₁₃₄`).
2. **Section 2 (`branchIIb_case2A`):**
   - Eliminates `A₀,₀₀ ≠ 0 ∨ B₁,₀₀ ≠ 0` by comparing `t¹` coefficients of `U₁` vs `U_r` (`r ∈ {2, 3, 4}`) at `t = a₂₃₄ → 0`.
3. **Section 3 (`branchIIb_A1_00_eq_zero`, Subcase 2B-1):**
   - Given `A₀,₀₀ = B₁,₀₀ = 0`, eliminates `A₁,₀₀ ≠ 0`: `s = a₁₃₄ = 0` forces `y₁ ∣ B₁` (`B₁ = y₁ B₂`), then kills `w₂₃ ∣ B₂`, `y₁ ∣ A₀`, and the main case `y₁ ∤ A₀ ∧ w₂₃ ∤ B₂` (via pure polynomial `D(T_i), N(T_i)` identities and the single evaluation `t = a₂₃₄ = -D/N` or `t → ∞`).
4. **Section 4 (`branchIIb_kill_all_zero`, `not_branchIIb_const`, `not_branchII_const`, Subcase 2B-2):**
   - Given `A₀,₀₀ = B₁,₀₀ = A₁,₀₀ = 0`: kills `Δ₁ = 0` via `ratio_const_of_equal_upper1_234`;
     for `Δ₁ ≠ 0`, kills `A₀|_{w₁₃=y₂=0} ≠ 0` and `A₀|_{w₁₂=y₃=0} ≠ 0` via `wronskianSub P (w3Sub 2/3) = 0`,
     reduces `B₁|_{T₀} = y₂ y₃ (w₁₂ - w₁₃) R` via the 27-term `S₁` + `(α, β)` ring identity,
     proves `Δ₁|_{w₁₂ = w₁₃} ≠ 0` via `a₁₂₄`-absence from `U₃`, and derives `Δ₁|_{w₁₂ = w₁₃} = 0`
     from `a₁₂₃`-variation on `U₁|_{T₀}` vs `L₃`.
-/
