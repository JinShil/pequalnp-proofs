import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower

theorem listSingletonCertified {α : Type} (L : List α) (f : α → Bool) (p : α)
    (listed : L = [p]) (ok : f p = true) : L.all f = true := by
  cases listed
  simpa only [List.all_cons, List.all_nil, Bool.and_true] using ok

theorem resultAtBudget (run : Nat → Bool → St → Bool) (i j : Nat) (s : Bool × St)
    (same : i = j) (proved : !run i s.1 s.2 = true) : !run j s.1 s.2 = true := by
  cases same
  exact proved

end PEqualNP.Lease125030FastLower
