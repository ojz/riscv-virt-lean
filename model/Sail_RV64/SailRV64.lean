import SailRV64.SailRV64
import SailRV64.Option
import SailRV64.Flow
import SailRV64.Arith
import SailRV64.String
import SailRV64.Mapping
import SailRV64.Vector
import SailRV64.HexBits
import SailRV64.HexBitsSigned
import SailRV64.DecBits
import SailRV64.Common
import SailRV64.Nan
import SailRV64.Inf
import SailRV64.Sign
import SailRV64.Zero
import SailRV64.Normal
import SailRV64.Rounding
import SailRV64.ArithInternal
import SailRV64.Eq
import SailRV64.Ne
import SailRV64.Lt
import SailRV64.LtQuiet
import SailRV64.Le
import SailRV64.LeQuiet
import SailRV64.Gt
import SailRV64.GtQuiet
import SailRV64.Ge
import SailRV64.GeQuiet
import SailRV64.Classify
import SailRV64.Prelude
import SailRV64.Errors
import SailRV64.AextTypes
import SailRV64.ZicbomTypes
import SailRV64.ZicbopTypes
import SailRV64.PmTypes
import SailRV64.IsaVersion
import SailRV64.Xlen
import SailRV64.Flen
import SailRV64.Vlen
import SailRV64.MemAddrtype
import SailRV64.MemMetadata
import SailRV64.Arithmetic
import SailRV64.RangeUtil
import SailRV64.FloatClassify
import SailRV64.RvfiDii
import SailRV64.RvfiDiiV1
import SailRV64.RvfiDiiV2
import SailRV64.PlatformConfig
import SailRV64.Extensions
import SailRV64.TypesExt
import SailRV64.Types
import SailRV64.VmemTypes
import SailRV64.Result
import SailRV64.Common0
import SailRV64.ReadWriteV2
import SailRV64.PhysMemInterface
import SailRV64.MemTypeUtils
import SailRV64.Callbacks
import SailRV64.RegType
import SailRV64.Regs
import SailRV64.PcAccess
import SailRV64.SysRegs
import SailRV64.Events
import SailRV64.ExtRegs
import SailRV64.InterruptInterface
import SailRV64.InterruptRegs
import SailRV64.Counters
import SailRV64.AddrChecks
import SailRV64.SysExceptions
import SailRV64.SyncException
import SailRV64.PmpRegs
import SailRV64.PmpControl
import SailRV64.BaseTypes
import SailRV64.MextTypes
import SailRV64.HextTypes
import SailRV64.StateenRegs
import SailRV64.FregType
import SailRV64.FdextRegs
import SailRV64.VregType
import SailRV64.VextRegs
import SailRV64.VextControl
import SailRV64.TypesKext
import SailRV64.ZicsrTypes
import SailRV64.Smcntrpmf
import SailRV64.SdtrigTypeUtils
import SailRV64.SdtrigTypes
import SailRV64.SdtrigRegs
import SailRV64.SdtrigControl
import SailRV64.CfiTypes
import SailRV64.ZicfilpRegs
import SailRV64.StateenAccessChecks
import SailRV64.PmUtils
import SailRV64.SysControl
import SailRV64.SimpleInterruptGenerator
import SailRV64.Platform
import SailRV64.InterruptImplementation
import SailRV64.MemUtils
import SailRV64.SplitAccessUtils
import SailRV64.Pma
import SailRV64.Mem
import SailRV64.VmemPte
import SailRV64.VmemPtw
import SailRV64.Callbacks0
import SailRV64.VmemTlb
import SailRV64.Vmem
import SailRV64.InstsBegin
import SailRV64.VmemUtils
import SailRV64.ZicfilpInsts
import SailRV64.BaseInsts
import SailRV64.ZaamoInsts
import SailRV64.MextInsts
import SailRV64.HextInsts
import SailRV64.FextInsts
import SailRV64.DextInsts
import SailRV64.ZfhInsts
import SailRV64.ZfaInsts
import SailRV64.ZkrControl
import SailRV64.ZicsrInsts
import SailRV64.ZicfissRegs
import SailRV64.ZicbomInsts
import SailRV64.Ssqosid
import SailRV64.InstsEnd
import SailRV64.CsrEnd
import SailRV64.StepCommon
import SailRV64.StepExt
import SailRV64.DecodeExt
import SailRV64.FetchRvfi
import SailRV64.Fetch
import SailRV64.TransformedInst
import SailRV64.Step
import SailRV64.ValidateConfig
import SailRV64.DeviceTree
import SailRV64.Model

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

-- https://github.com/leanprover/lean4/issues/13858
-- https://github.com/leanprover/lean4/issues/15685
set_option backward.do.legacy true

-- https://github.com/leanprover/lean4/issues/15661
set_option cleanup.letToHave false

open Sail
open Sail.ArchSem

namespace SailRV64

open ArchSem

namespace Functions

open xRET_type
open wxfunct6
open wvxfunct6
open wvvfunct6
open wvfunct6
open write_kind
open wmvxfunct6
open wmvvfunct6
open vxsgfunct6
open vxmsfunct6
open vxmfunct6
open vxmcfunct6
open vxfunct6
open vxcmpfunct6
open vvmsfunct6
open vvmfunct6
open vvmcfunct6
open vvfunct6
open vvcmpfunct6
open vstart_class
open vregno
open vregidx
open vmlsop
open vlewidth
open visgfunct6
open virtaddr
open vimsfunct6
open vimfunct6
open vimcfunct6
open vifunct6
open vicmpfunct6
open vfwunary0
open vfunary1
open vfunary0
open vfnunary0
open vextfunct6
open vector_support
open uop
open trigger_addr_type
open tdata
open stateen_bit
open sopw
open sop
open seed_opst
open rounding_mode
open ropw
open rop
open rmvvfunct6
open rivvfunct6
open rfwvvfunct6
open rfvvfunct6
open regno
open regidx
open read_kind
open pte_check_failure
open pmpAddrMatch
open physaddr
open page_based_mem_type
open option
open nxsfunct6
open nxfunct6
open nvsfunct6
open nvfunct6
open nisfunct6
open nifunct6
open mvxmafunct6
open mvxfunct6
open mvvmafunct6
open mvvfunct6
open mmfunct6
open misaligned_exception
open mem_payload
open maskfunct3
open mask_type
open loop_chain_state
open landing_pad_expectation
open iop
open instruction
open indexed_mop
open hlvop
open fwvvmafunct6
open fwvvfunct6
open fwvfunct6
open fwvfmafunct6
open fwvffunct6
open fwffunct6
open fvvmfunct6
open fvvmafunct6
open fvvfunct6
open fvfmfunct6
open fvfmafunct6
open fvffunct6
open fregno
open fregidx
open float_class
open f_un_x_op_H
open f_un_x_op_D
open f_un_rm_xf_op_S
open f_un_rm_xf_op_H
open f_un_rm_xf_op_D
open f_un_rm_fx_op_S
open f_un_rm_fx_op_H
open f_un_rm_fx_op_D
open f_un_rm_ff_op_S
open f_un_rm_ff_op_H
open f_un_rm_ff_op_D
open f_un_op_x_S
open f_un_op_f_S
open f_un_f_op_H
open f_un_f_op_D
open f_madd_op_S
open f_madd_op_H
open f_madd_op_D
open f_bin_x_op_H
open f_bin_x_op_D
open f_bin_rm_op_S
open f_bin_rm_op_H
open f_bin_rm_op_D
open f_bin_op_x_S
open f_bin_op_f_S
open f_bin_f_op_H
open f_bin_f_op_D
open extension
open exception
open event_csr
open csrop
open cregidx
open checked_cbop
open cfregidx
open cbop_zicbop
open cbop_zicbom
open cbie
open cacheop
open breakpoint_cause
open bop
open barrier_kind
open amoop
open agtype
open access_kind
open XtvecModeReservedBehavior
open XipReadType
open XenvcfgCbieReservedBehavior
open WaitReason
open VectorHalf
open Trigger
open Trig_Type
open Trig_Match
open Trig_Action
open TrapVectorMode
open TrapCause
open TranslationStage
open Step
open Splittability
open Software_Check_Code
open Signedness
open Sdtrig_breakpoint_reentrancy
open SWCheckCodes
open SATPMode
open Reservability
open Register
open RV32ZdinxOddRegisterReservedBehavior
open Privileged_ISA_Version
open Privilege
open PointerMaskingMode
open PmpWriteOnlyReservedBehavior
open PmpAddrMatchType
open PTW_Error
open PTE_Check
open PM_Ext
open OOBVstartReservedBehavior
open MemoryTriggerPayload
open MemoryRegionType
open MemoryAccessType
open InterruptType
open IllegalVtypeReservedBehavior
open ISA_Format
open Hit
open HartState
open HGATPMode
open FflagsDirtyPolicy
open FetchResult
open FetchBytes_Result
open FeatureEnabledResult
open FcsrRmReservedBehavior
open Ext_DataAddr_Check
open ExtStatus
open ExtContextPolicy
open ExecutionResult
open ExceptionType
open Event
open Compare_Selection
open CSRCheckResult
open CSRBitConfig
open CSRAccessType
open AtomicSupport
open Architecture
open AmocasOddRegisterReservedBehavior

def initialize_registers (_ : Unit) : Unit :=
  ()

def sail_model_init (x_0 : Unit) : SailM Unit := do
  writeReg fp_rounding_global fp_rounding_default
  writeReg misa (_update_Misa_MXL (Mk_Misa (zeros (n := 64))) (architecture_bits_forwards RV64))
  writeReg mstatus (let mxl := (architecture_bits_forwards RV64)
  (_update_Mstatus_UXL
    (_update_Mstatus_SXL (Mk_Mstatus (zeros (n := 64)))
      (if (((xlen != 32) && (hartSupports Ext_S)) : Bool)
      then mxl
      else (zeros (n := 2))))
    (if (((xlen != 32) && (hartSupports Ext_U)) : Bool)
    then mxl
    else (zeros (n := 2)))))
  writeReg vsstatus (_update_Mstatus_UXL (Mk_Mstatus (zeros (n := 64)))
    (architecture_bits_forwards RV64))
  writeReg hstateen0 (Mk_Hstateen0 (zeros (n := 64)))
  writeReg hstateen1 (Mk_Hstateen1 (zeros (n := 64)))
  writeReg hstateen2 (Mk_Hstateen2 (zeros (n := 64)))
  writeReg hstateen3 (Mk_Hstateen3 (zeros (n := 64)))
  writeReg mstateen1 (Mk_Mstateen1 (zeros (n := 64)))
  writeReg mstateen2 (Mk_Mstateen2 (zeros (n := 64)))
  writeReg mstateen3 (Mk_Mstateen3 (zeros (n := 64)))
  writeReg mstateen0 (Mk_Mstateen0 (zeros (n := 64)))
  writeReg sstateen0 (Mk_Sstateen0 (zeros (n := 32)))
  writeReg sstateen1 (Mk_Sstateen1 (zeros (n := 32)))
  writeReg sstateen2 (Mk_Sstateen2 (zeros (n := 32)))
  writeReg sstateen3 (Mk_Sstateen3 (zeros (n := 32)))
  writeReg senvcfg (← (legalize_senvcfg (Mk_SEnvcfg (zeros (n := 64))) (zeros (n := 64))))
  writeReg mseccfg (← (legalize_mseccfg (Mk_Seccfg (zeros (n := 64))) (zeros (n := 64))))
  writeReg menvcfg (← (legalize_menvcfg (Mk_MEnvcfg (zeros (n := 64))) (zeros (n := 64))))
  writeReg henvcfg (← (legalize_henvcfg (Mk_HEnvcfg (zeros (n := 64))) (zeros (n := 64))))
  writeReg hstatus (_update_Hstatus_VSXL (Mk_Hstatus (zeros (n := 64)))
    (architecture_bits_forwards RV64))
  writeReg mcountinhibit (Mk_Counterin (zeros (n := 32)))
  writeReg mvendorid (← (to_bits_checked (l := 32) (0 : Int)))
  writeReg mimpid (← (to_bits_checked (l := 64) (0 : Int)))
  writeReg marchid (← (to_bits_checked (l := 64) (42 : Int)))
  writeReg mhartid (← (to_bits_checked (l := 64) (0 : Int)))
  writeReg mconfigptr (zeros (n := 64))
  writeReg hgeie (zeros (n := 64))
  writeReg sig_hgeip (zeros (n := 64))
  writeReg sig_meip 0#1
  writeReg sig_seip 0#1
  writeReg sig_ssip 0#1
  writeReg msip (zeros (n := 32))
  writeReg sig_msip 0#1
  writeReg written_event_index none
  writeReg triggers (vectorInit trig_reset_val)
  writeReg tselect (zeros (n := 64))
  writeReg written_trigger_index none
  writeReg tcontrol (Mk_TControl (zeros (n := 64)))
  writeReg scontext (Mk_SContext (zeros (n := 64)))
  writeReg mcontext (Mk_MContext (zeros (n := 64)))
  writeReg pc_reset_address (zeros (n := 64))
  writeReg htif_tohost_base none
  writeReg htif_tohost (zeros (n := 64))
  writeReg htif_done false
  writeReg htif_exit_code (zeros (n := 64))
  writeReg htif_cmd_write (zeros (n := 1))
  writeReg htif_payload_writes (zeros (n := 4))
  writeReg pma_regions [{ base := 
                            0b0000000000000000000000000000000000000000000000000001000000000000#64
                          size := 
                            0b0000000000000000000000000000000000000000000000000001000000000000#64
                          attributes := 
                            { mem_type := IOMemory
                              cacheable := true
                              coherent := false
                              executable := false
                              readable := true
                              writable := false
                              read_idempotent := true
                              write_idempotent := true
                              misaligned_exceptions := 
                                { load_store := none
                                  vector := none
                                  amo := AccessFault
                                  lrsc := AccessFault }
                              atomic_support := AMONone
                              reservability := RsrvNone
                              supports_cbo_zero := false
                              supports_pte_read := false
                              supports_pte_write := false
                              misaligned_atomicity_granule_size_exp := 0
                              vector_misaligned_atomicity_granule_size_exp := 0 }
                          include_in_device_tree := false }, { base := 
                                                                 0b0000000000000000000000000000000000000000000100000001000000000000#64
                                                               size := 
                                                                 0b0000000000000000000000000000000000000000000000000001000000000000#64
                                                               attributes := 
                                                                 { mem_type := IOMemory
                                                                   cacheable := false
                                                                   coherent := true
                                                                   executable := false
                                                                   readable := true
                                                                   writable := true
                                                                   read_idempotent := false
                                                                   write_idempotent := false
                                                                   misaligned_exceptions := 
                                                                     { load_store := none
                                                                       vector := none
                                                                       amo := AccessFault
                                                                       lrsc := AccessFault }
                                                                   atomic_support := AMONone
                                                                   reservability := RsrvNone
                                                                   supports_cbo_zero := false
                                                                   supports_pte_read := false
                                                                   supports_pte_write := false
                                                                   misaligned_atomicity_granule_size_exp := 
                                                                     0
                                                                   vector_misaligned_atomicity_granule_size_exp := 
                                                                     0 }
                                                               include_in_device_tree := false }, { base := 
                                                                                                      0b0000000000000000000000000000000000000010000000000000000000000000#64
                                                                                                    size := 
                                                                                                      0b0000000000000000000000000000000000010000000000000000000000000000#64
                                                                                                    attributes := 
                                                                                                      { mem_type := 
                                                                                                          IOMemory
                                                                                                        cacheable := 
                                                                                                          false
                                                                                                        coherent := 
                                                                                                          true
                                                                                                        executable := 
                                                                                                          false
                                                                                                        readable := 
                                                                                                          true
                                                                                                        writable := 
                                                                                                          true
                                                                                                        read_idempotent := 
                                                                                                          false
                                                                                                        write_idempotent := 
                                                                                                          false
                                                                                                        misaligned_exceptions := 
                                                                                                          { load_store := 
                                                                                                              none
                                                                                                            vector := 
                                                                                                              none
                                                                                                            amo := 
                                                                                                              AccessFault
                                                                                                            lrsc := 
                                                                                                              AccessFault }
                                                                                                        atomic_support := 
                                                                                                          AMONone
                                                                                                        reservability := 
                                                                                                          RsrvNone
                                                                                                        supports_cbo_zero := 
                                                                                                          false
                                                                                                        supports_pte_read := 
                                                                                                          false
                                                                                                        supports_pte_write := 
                                                                                                          false
                                                                                                        misaligned_atomicity_granule_size_exp := 
                                                                                                          0
                                                                                                        vector_misaligned_atomicity_granule_size_exp := 
                                                                                                          0 }
                                                                                                    include_in_device_tree := 
                                                                                                      false }, { base := 
                                                                                                                   0b0000000000000000000000000000000010000000000000000000000000000000#64
                                                                                                                 size := 
                                                                                                                   0b0000000000000000000000000000000010000000000000000000000000000000#64
                                                                                                                 attributes := 
                                                                                                                   { mem_type := 
                                                                                                                       MainMemory
                                                                                                                     cacheable := 
                                                                                                                       true
                                                                                                                     coherent := 
                                                                                                                       true
                                                                                                                     executable := 
                                                                                                                       true
                                                                                                                     readable := 
                                                                                                                       true
                                                                                                                     writable := 
                                                                                                                       true
                                                                                                                     read_idempotent := 
                                                                                                                       true
                                                                                                                     write_idempotent := 
                                                                                                                       true
                                                                                                                     misaligned_exceptions := 
                                                                                                                       { load_store := 
                                                                                                                           none
                                                                                                                         vector := 
                                                                                                                           none
                                                                                                                         amo := 
                                                                                                                           AccessFault
                                                                                                                         lrsc := 
                                                                                                                           AccessFault }
                                                                                                                     atomic_support := 
                                                                                                                       AMOCASQ
                                                                                                                     reservability := 
                                                                                                                       RsrvEventual
                                                                                                                     supports_cbo_zero := 
                                                                                                                       true
                                                                                                                     supports_pte_read := 
                                                                                                                       true
                                                                                                                     supports_pte_write := 
                                                                                                                       true
                                                                                                                     misaligned_atomicity_granule_size_exp := 
                                                                                                                       4
                                                                                                                     vector_misaligned_atomicity_granule_size_exp := 
                                                                                                                       4 }
                                                                                                                 include_in_device_tree := 
                                                                                                                   true }]
  writeReg tlb (vectorInit none)
  writeReg ssp (zeros (n := 64))
  writeReg hart_state (HART_ACTIVE ())
  (pure (initialize_registers ()))

end SailRV64.Functions
