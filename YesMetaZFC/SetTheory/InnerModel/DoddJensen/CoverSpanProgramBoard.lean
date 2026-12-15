import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanWitness

/-! # 从带固定参数的二元询问分离实际关系 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {Γ ω X U c R Y V d S T W j f g D E θ ν p κ δ P η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
include Z


theoremₛ Dj_query_d.program_board_l (hw : M.IsOmega ω) (tr : M.TransitiveSet H)
    {T : M.Domain → M.Domain → Prop}
    (query : Dj_query_d N (n := 2) (fun x => T (x 0).val (x 1).val)) :
    Rj_rel_d H (Dj_coal_d k ω H c) T := by
  obtain ⟨a,i,s,prog,read⟩ := query.binary_code_l Z hw src tr
  obtainₛ B, prod := ⟪H × H⟫ using I
  obtainₛ R, sep := ⟪p ∈ B | ∃ x ∈ H, ∃ y ∈ H,
    kpair0_sat_l(p,x,y) ∧ Ssk_wit_d(ω,c,H,y,a,i,s,x)⟫
  have graph x (xh : M.mem x H) y (yh : M.mem y H) :
      Rd_entry_d x y R ↔ Ssk_wit_d I ω c H y a i s x := by
    constructor
    · rintro ⟨p,tag,pr⟩
      obtain_dep ⟨_,_,_,_,pair,val⟩ := ((sep _).mp pr).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag pair
      exact val
    · intro hy
      obtain ⟨p,tag⟩ := I.total x y
      exact ⟨p,tag,(sep p).mpr ⟨(prod p).mpr ⟨x,xh,y,yh,tag⟩,x,xh,y,yh,tag,hy⟩⟩
  exact ⟨R,⟨a,i,s,prog,graph⟩,fun x xh y yh =>
    (graph x xh y yh).trans (read ⟨y,yh⟩ ⟨x,xh⟩)⟩

theoremₛ Dj_query_d.flame_board_l (hw : M.IsOmega ω) (tr : M.TransitiveSet H)
    {T : M.Domain → M.Domain → Prop}
    (query : Dj_query_d N (n := 2) (fun x => T (x 0).val (x 1).val)) :
    Rj_rel_d H (Dj_flame_d k ω H Γ c) T := by
  obtain_dep ⟨R,prog,read⟩ := query.program_board_l Z src hw tr
  exact ⟨R,prog.flame_l Z,read⟩

end YesMetaZFC.SetTheory.InnerModel
