module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1_BankA
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1_BankB
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1_BankC
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1_BankD

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1

open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def bank : NodeBank := [shard0, shard1, shard2, shard3, shard4, shard5, shard6, shard7, shard8, shard9, shard10, shard11, shard12, shard13, shard14, shard15, shard16, shard17]

end IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1
