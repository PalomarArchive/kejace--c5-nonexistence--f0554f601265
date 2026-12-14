module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1_Bank
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1_Defs
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1_Check3c1
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1_Check3c2
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1_Check3c3
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1_Check3c4

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1

open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open IntegrableSystems.BHCC.GlobalO1Branch1

private theorem list_all_quad {α : Type*} (p : α → Bool) (l : List α)
    (h1 : (l.take 100).all p = true)
    (h2 : ((l.drop 100).take 100).all p = true)
    (h3 : ((l.drop 200).take 100).all p = true)
    (h4 : (l.drop 300).all p = true) :
    l.all p = true := by
  have h34 : (l.drop 200).all p = true := by
    rw [← List.take_append_drop 100 (l.drop 200), List.all_append, h3, Bool.true_and, List.drop_drop]
    exact h4
  have h234 : (l.drop 100).all p = true := by
    rw [← List.take_append_drop 100 (l.drop 100), List.all_append, h2, Bool.true_and, List.drop_drop]
    exact h34
  rw [← List.take_append_drop 100 l, List.all_append, h1, Bool.true_and]
  exact h234

theorem stepCh16_ok : checkStepChunk bank chartGuards stepCh16 = true :=
  list_all_quad (checkBankStep bank chartGuards) stepCh16
    stepCh16_q1_ok stepCh16_q2_ok stepCh16_q3_ok stepCh16_q4_ok

end IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1
