module

public import Record.Data

@[expose] public section

namespace Record
set_option maxRecDepth 16384
set_option maxHeartbeats 100000000
theorem ok_batch0 : batch0.all accepted = true := by decide +kernel
theorem ok_batch1 : batch1.all accepted = true := by decide +kernel
theorem ok_batch2 : batch2.all accepted = true := by decide +kernel
theorem ok_batch3 : batch3.all accepted = true := by decide +kernel
theorem ok_batch4 : batch4.all accepted = true := by decide +kernel
theorem ok_batch5 : batch5.all accepted = true := by decide +kernel
theorem ok_batch6 : batch6.all accepted = true := by decide +kernel
theorem ok_batch7 : batch7.all accepted = true := by decide +kernel
theorem ok_batch8 : batch8.all accepted = true := by decide +kernel
theorem ok_batch9 : batch9.all accepted = true := by decide +kernel
theorem ok_batch10 : batch10.all accepted = true := by decide +kernel
theorem ok_batch11 : batch11.all accepted = true := by decide +kernel
theorem ok_batch12 : batch12.all accepted = true := by decide +kernel
theorem ok_batch13 : batch13.all accepted = true := by decide +kernel
theorem ok_batch14 : batch14.all accepted = true := by decide +kernel
theorem ok_batch15 : batch15.all accepted = true := by decide +kernel
theorem ok_batch16 : batch16.all accepted = true := by decide +kernel
theorem ok_batch17 : batch17.all accepted = true := by decide +kernel
theorem ok_batch18 : batch18.all accepted = true := by decide +kernel
theorem ok_batch19 : batch19.all accepted = true := by decide +kernel
theorem ok_batch20 : batch20.all accepted = true := by decide +kernel
theorem ok_batch21 : batch21.all accepted = true := by decide +kernel
theorem ok_batch22 : batch22.all accepted = true := by decide +kernel
theorem ok_batch23 : batch23.all accepted = true := by decide +kernel
theorem all_checked : checked table items = true := by
  change items.all accepted = true
  simp only [items, List.all_append, ok_batch0, ok_batch1, ok_batch2, ok_batch3, ok_batch4, ok_batch5, ok_batch6, ok_batch7, ok_batch8, ok_batch9, ok_batch10, ok_batch11, ok_batch12, ok_batch13, ok_batch14, ok_batch15, ok_batch16, ok_batch17, ok_batch18, ok_batch19, ok_batch20, ok_batch21, ok_batch22, ok_batch23, Bool.and_self]
end Record
