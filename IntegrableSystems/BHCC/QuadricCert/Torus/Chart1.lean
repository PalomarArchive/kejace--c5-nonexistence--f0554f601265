module

public import IntegrableSystems.BHCC.QuadricCert.Torus.AxisRev
public import IntegrableSystems.BHCC.QuadricCert.Torus.Chart2

/-!
# Guarded torus chart 1 (`r 1 + 1 ≠ 0`)

Derived from `chart2_exists_mobius` via coordinate reversal `Fin.rev` (`1 ↔ 2`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.Torus

theorem chart1_exists_mobius {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hr : ∀ i : Fin 4, r i ≠ 0) (haxis : r 1 + 1 ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h))) :
    ∃ κ : K, ∀ k : Fin 120, h k = κ * mobiusH r k :=
  exists_mobius_of_rev hc fun hc' ↦
    chart2_exists_mobius (fun i ↦ hr i.rev) (by simpa using haxis) hc'

end IntegrableSystems.BHCC.QuadricCert.Torus
