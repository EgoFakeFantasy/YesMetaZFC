import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverColorGuard

/-! # 从代表库存到同一次长幂的常值图

库存可以直接来自本层，也可以来自任意已由对象程序核验的低层读名。
两种情形均从原坍塌导出代表选择、切片以及原基的完整公式选择。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ A η L δ Y j B d C Q R U T F m β : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {hs : Spred_d I d C Q R}

variable (hw : M.IsOmega ω) (ke : M.mem κ η) (le : M.IsLimitOrdinal η)
  (ll : Ja_value_d A η L) (lim : M.IsLimitOrdinal κ)
  (s : Dj_frame_d k κ L δ Y j) (kd : M.mem κ δ)
  (ob : M.IsOrdinal β) (ly : Ja_value_d A β C) (kc : M.mem κ C)
  (ac : M.mem A C) (cc : Dj_core_d k ω C) (raw : Dj_ext_raw_d k κ δ j U T F)


include hw ke le ll lim s kd ob ly kc ac cc raw

theoremₛ Dj_color_input_d.table_l (input : Dj_color_input_d k ω κ A L d C Q U) :
    ∃ m, Dj_color_table_d k ω κ A L δ Y j hs U T F m := by
  have sk := (ja_value_trans_l K ly) _ kc
  rcases input with ⟨⟨_,_,cut,_,cp,_,inc,⟨ρ,proj,kp⟩,old⟩,pool⟩ |
    ⟨c,X,P,D,H,G,⟨⟨α,oa,lx⟩,⟨S,low⟩,cut,cx,cp,ax,inc,⟨ρ,proj,kp⟩,old⟩,mach,pool,stock⟩
  · have am : Ra_closed_d Q C := ⟨(ja_value_closed_l K ob ly).1,cut⟩
    have real : Dj_real_d k κ L δ δ Y j C U T F :=
      ⟨pool.amen_extender_l Z hw ob ly hs am ke le ll inc proj kp old lim s kd,
        pool.amen_reindex_l Z hw ob ly hs am ac sk inc,
        pool.amen_distinguish_l Z hw ob ly hs am ac sk,raw⟩
    have choice := pool.amen_choice_l Z hw ob ly hs am ac ke le ll inc proj kp old
    obtain_dep ⟨m,main⟩ := real.principal_map_l Z (fun _ xh =>
      pool.amen_constant_l Z hw ob ly hs am ac sk xh)
    refine ⟨m,real,choice,main,fun _ hg => pool.amen_core_l Z hw ob ly hs am cc cp kc hg,?_,
      pool.table_trace_l Z hw ob ly (low := hs) am proj kp old sk,
      pool.table_pick_l Z hw ob ly (low := hs) am ac sk,?_⟩
    · let p : Formula 1 2 := Formula.extensionalEq (.bound 1) (.bound 0)
      have dd : p.IsDelta0 := .atom ..
      have closed : p.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
      obtain_dep ⟨g,gu,res⟩ := pool.amen_witness_l Z hw ob ly hs am ac sk (P := fun i a => i.val = a.val)
        ((dj_amen_pure_l Z ly hs dd closed).iff_l fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
        (fun i _ => ⟨i,rfl⟩)
      refine ⟨g,gu,fun i ik => ?_⟩
      obtain_dep ⟨x,xc,ix⟩ := (real.functions g gu).2.1 i ik
      have e : i = x := res ⟨i,sk _ ik⟩ ⟨x,xc⟩ ix
      exact e.symm ▸ ix
    · intro a V src n h hg φ hp cp₀ all
      exact pool.amen_uniform_l Z hw ob ly src hs am ac sk h hg hp cp₀ all
  · have am : Ra_closed_d P X := ⟨(ja_value_closed_l K oa lx).1,cut⟩
    have kx := inc _ (ja_value_ordinals_l K le.1 ll κ ke)
    obtain ⟨f,idx⟩ := mach.decode_l Z hw oa lx low am hs (ja_value_trans_l K ly)
      (ja_value_closed_l K ob ly).1
    have real := stock.real_l Z hw oa lx am cx cp kx ax cc f pool ke le ll inc proj kp old lim ly s kd raw
    obtain_dep ⟨m,main⟩ := real.principal_map_l Z (fun _ yc =>
      stock.constant_l Z hw oa lx am cx cp kx ax cc f pool yc)
    have choice := stock.choice_l Z hw oa lx am cx cp kx ax cc f pool ke le ll inc proj kp old ly
    obtain ⟨trc,pick⟩ := stock.table_access_l Z hw oa lx am cx cp kx ax cc f pool ke le ll inc proj kp old
    exact ⟨m,real,choice,main,fun h hu => ((stock h).mp hu).2.1,
      stock.identity_l Z hw oa lx am cx cp kx ax cc f pool sk idx,trc,pick,
      fun src => stock.base_l Z hw oa lx am cx cp kx ax cc f pool ly ac src⟩

end YesMetaZFC.SetTheory.InnerModel
