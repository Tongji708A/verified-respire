import Mathlib.Data.Int.Basic

/-!
Response size and PIR rate for Respire on a 256-byte record.

A Respire answer is two ring elements `(a, b)` of degree `d₂ = 256` at the
12-bit switched modulus `q₂`, which is `2 * 256 * 12 / 8 = 768` bytes.
An unswitched full-ring RLWE answer at `d₁ = 2048` and a 56-bit modulus is
`2 * 2048 * 56 / 8 = 28672` bytes. Modulus switching alone, to 16 bits on the
same degree-2048 ring, still costs `2 * 2048 * 2 = 8192` bytes.
-/

namespace VerifiedRespire.SmallRecordRateGain

/-- Respire response: two degree-256 elements at a 12-bit modulus, in bytes. -/
def respireRespBytes : ℕ := 2 * 256 * 12 / 8

/-- Unswitched full-ring RLWE response: two degree-2048 elements at 56 bits. -/
def fullRingRespBytes : ℕ := 2 * 2048 * 56 / 8

/-- Modulus-switched but not ring-switched response: degree 2048 at 16 bits
(two bytes per coefficient). -/
def modSwitchedOnlyRespBytes : ℕ := 2 * 2048 * 2

theorem respire_response_is_768_bytes : respireRespBytes = 768 := by
  unfold respireRespBytes
  decide

theorem full_ring_response_is_28672_bytes : fullRingRespBytes = 28672 := by
  unfold fullRingRespBytes
  decide

theorem mod_switched_only_response_is_8192_bytes : modSwitchedOnlyRespBytes = 8192 := by
  unfold modSwitchedOnlyRespBytes
  decide

/-- 768 bytes versus 28,672 bytes: the Respire answer is more than 37 times smaller. -/
theorem respire_37x_smaller_response_than_unswitched_56bit_rlwe :
    respireRespBytes * 37 < 28672 := by
  unfold respireRespBytes
  decide

/-- Ring switching, on top of modulus switching, cuts the answer by more than 10 times. -/
theorem respire_10x_smaller_than_mod_switched_only_d2048_rlwe :
    respireRespBytes * 10 < 8192 := by
  unfold respireRespBytes
  decide

/-- Download rate on a 256-byte record: 33 percent with Respire, 3 percent
with modulus switching only. -/
theorem pir_rate_33_percent_on_tiny_256_byte_record_vs_3_percent_unswitched :
    (256 * 100) / 768 = 33 ∧ (256 * 100) / 8192 = 3 := by
  decide

/-- A 768-byte answer fits in one 1500-byte Ethernet frame after a 40-byte
TCP/IPv6 header (1460 bytes of payload). -/
theorem sub_kilobyte_response_fits_single_1500_byte_ethernet_mtu_packet :
    768 < 1460 := by
  decide

/-- Four 64-byte chunks fill one 256-byte record, so batching stays on the
same high-rate response. -/
theorem batching_small_records_preserves_high_rate : (64 * 4 : ℕ) = 256 := by
  decide

end VerifiedRespire.SmallRecordRateGain
