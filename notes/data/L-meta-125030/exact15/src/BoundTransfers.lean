import ExactAllOne

namespace PEqualNP.Lease125030FastLower

theorem bound_for_smaller_bank {raw restricted : List Nat} {cell budget : Nat}
    (included : restricted ⊆ raw) (bound : SubRefuteOneOf raw cell budget) :
    SubRefuteOneOf restricted cell budget := by
  intro inverter candidate
  apply bound inverter
  apply build_subset candidate
  intro w listed
  simp only [avMOf, Finset.mem_filter, List.mem_toFinset, List.mem_map] at listed ⊢
  obtain ⟨⟨word, member, eq⟩, zero, one⟩ := listed
  exact ⟨⟨word,included member,eq⟩,zero,one⟩

theorem remove_row_two_bound {cell k : Nat} (h : SubRefuteOneOf INP_ALL cell k) :
    SubRefuteOneOf rawNoR2 cell k :=
  bound_for_smaller_bank List.filter_sublist.subset h

theorem remove_row_five_bound {cell k : Nat} (h : SubRefuteOneOf INP_ALL cell k) :
    SubRefuteOneOf rawNoR5 cell k :=
  bound_for_smaller_bank List.filter_sublist.subset h


theorem transfer_b3c03cb (source : SubRefuteOneOf INP_ALL 0xd3403cf 8) :
    SubRefuteOneOf INP_ALL 0xb3c03cb 8 :=
  transport_restricted_bound [(31,32), (30,33), (25,26), (24,27), (13,14), (12,15), (7,8), (6,9), (5,23), (4,22), (3,18), (2,19), (1,20), (0,21)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) source

theorem transfer_aebac002b (source : SubRefuteOneOf INP_ALL 0x175c05d7 9) :
    SubRefuteOneOf INP_ALL 0xaebac002b 9 :=
  transport_restricted_bound [(22,23), (20,21), (18,19), (11,28), (11,35), (11,16), (10,29), (10,34), (10,17), (9,26), (9,33), (9,14), (8,27), (8,32), (8,15), (7,24), (7,31), (7,12), (6,25), (6,30), (6,13), (4,5), (2,3), (0,1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) source

theorem transfer_aeba40029 (source : SubRefuteOneOf INP_ALL 0x175805d6 8) :
    SubRefuteOneOf INP_ALL 0xaeba40029 8 :=
  transport_restricted_bound [(22,23), (20,21), (18,19), (11,28), (11,35), (11,16), (10,29), (10,34), (10,17), (9,26), (9,33), (9,14), (8,27), (8,32), (8,15), (7,24), (7,31), (7,12), (6,25), (6,30), (6,13), (4,5), (2,3), (0,1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) source

theorem transfer_8eba4002b (source : SubRefuteOneOf INP_ALL 0x135805d7 8) :
    SubRefuteOneOf INP_ALL 0x8eba4002b 8 :=
  transport_restricted_bound [(22,23), (20,21), (18,19), (11,28), (11,35), (11,16), (10,29), (10,34), (10,17), (9,26), (9,33), (9,14), (8,27), (8,32), (8,15), (7,24), (7,31), (7,12), (6,25), (6,30), (6,13), (4,5), (2,3), (0,1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) source

theorem transfer_aeb00002b (source : SubRefuteOneOf rawNoR5 0x3cf00000f 8) :
    SubRefuteOneOf rawNoR5 0xaeb00002b 8 :=
  transport_restricted_bound [(32,35), (32,34), (26,29), (26,28), (20,23), (20,22), (14,17), (14,16), (8,11), (8,10), (2,5), (2,4)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) source

end PEqualNP.Lease125030FastLower
