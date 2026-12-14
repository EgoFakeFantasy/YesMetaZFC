import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenMaster
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowStatic

/-! # 低层上的主码与全高度询问相同

对低层内一项 q，相关的序数、函数在给定 q 的传递闭包中。
读高层的全高度询问，不需要自图固定某个中间高度。-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R l P G C Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z


theoremₛ Ra_mc_d.window_ceiling_l
    (ty : M.TransitiveSet Y) (yh : M.MemberSubset Y H)
    (ht : Ra_height_d θ Y) (hn : Ra_height_d ν H)
    (low : Ra_mc_d k ω l H θ p V) (all : Ra_mc_d k ω l H ν p W)
    (qy : M.mem q Y) : M.mem q V ↔ M.mem q W := by
  have sub : M.MemberSubset θ ν := fun x xt =>
    (hn x).mpr ⟨yh _ ((ht x).mp xt).1,((ht x).mp xt).2⟩
  rw [low q,all q]
  constructor
  · rintro ⟨x,t,j,s,tag,key,xt,⟨b,bw,fs⟩,rest⟩
    exact ⟨x,t,j,s,tag,key,sub x xt,⟨b,bw,fs.mono_target_l I sub⟩,rest⟩
  rintro ⟨x,t,j,s,tag,key,xn,⟨b,bw,fs⟩,rest⟩
  obtain ⟨xy,tt⟩ := tag.mem_l M ty qy
  have sy := (key.mem_l M ty tt).2
  refine ⟨x,t,j,s,tag,key,(ht x).mpr ⟨xy,((hn x).mp xn).2⟩,⟨b,bw,fs.1,fs.2.1,?_⟩,rest⟩
  intro i ib
  obtain_dep ⟨y,yn,iy⟩ := fs.2.2 i ib
  have yy := (rd_entry_transitive_l ty sy (show Rd_entry_d i y s from iy)).2
  exact ⟨y,(ht y).mpr ⟨yy,((hn y).mp yn).2⟩,iy⟩

theoremₛ Ra_mc_d.window_preserve_l {x y}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lh : Ja_value_d A β H)
    (hi : Spred_d I l H P C) (amen : Ra_closed_d P H)
    (ty : M.TransitiveSet Y) (yh : M.MemberSubset Y H) (ht : Ra_height_d θ Y)
    (code : Ra_mc_d k ω l H θ p V) (m : Spred_s1map_d I l C l C g hi.1 hi.1)
    (pp : Rd_entry_d p p g) (xy : Rd_entry_d x y g) (xx : M.mem x Y) (yy : M.mem y Y) :
    M.mem x V ↔ M.mem y V := by
  obtain_dep ⟨ν,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω ob
  have hn := ja_height_l Z hw ob mul lh
  obtain_dep ⟨W,all⟩ := ra_mc_exists_l Z (c := l) (C := H) (ρ := ν) (p := p) hw
  have ph := m.inject.1.input_mem_of_pairMember pp
  obtain_dep ⟨φ,hp,cp,read⟩ := all.amen_height_l Z hw ob lh hi amen hn ph
  refine (code.window_ceiling_l Z ty yh ht hn all xx).trans ?_
  refine (read ⟨x,yh x xx⟩).symm.trans ?_
  refine Iff.trans ?_ ((read ⟨y,yh y yy⟩).trans (code.window_ceiling_l Z ty yh ht hn all yy).symm)
  exact m.source φ cp hp _ _ (Fin.cases xy (Fin.cases pp fun j => j.elim0))


end YesMetaZFC.SetTheory.InnerModel
