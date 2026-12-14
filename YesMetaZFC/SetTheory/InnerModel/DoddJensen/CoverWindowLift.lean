import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowExtend
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowStatic

/-! # 把经过标记的低层 Σ₁ 嵌入升到实际的上一层

同一次高层坍塌扩张低层原图，并命中预先指定的高层参数。不需要上层
查询谓词是其定义域的元素；这里只用相对 rud 闭性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R P G l C Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



variable (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
  {lo : Spred_d I d Y V S} {hi : Spred_d I l H P C}
  (r : Dj_names_d k ω lo hi D G)

local_alias "N" => smdl_structure_l I (R := S) lo.1.2.1
local_alias "J" => smdl_structure_l I (R := C) hi.1.2.1
local_alias "Low" => {z // M.mem z Y}
local_alias "High" => {z // M.mem z H}

include oa ly r


theoremₛ Dj_names_d.window_lift_l
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lh : Ja_value_d A β H)
    (amen : Ra_closed_d P H) (yh : M.MemberSubset Y H)
    (q : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val G))
    (th : M.mem t H) :
    ∃ p, M.mem p Y ∧ ∀ {c X U R j B},
      ∀ sx : Spred_d I c X U R, Spred_s1map_d I c R d S j sx.1 lo.1 →
      M.TransitiveSet X → (∃ x, Rd_entry_d x p j) → Rd_entry_d B A j →
      ∃ γ F Q b L g, M.IsOrdinal γ ∧ M.MemberSubset γ β ∧
        Ja_value_d B γ F ∧ Ra_closed_d Q F ∧ M.MemberSubset X F ∧
        (∀ x y, Rd_entry_d x y j → Rd_entry_d x y g) ∧ (∃ x, Rd_entry_d x t g) ∧
        (∀ x y, Rd_entry_d x y g → ∃ a, (∃ b, Rd_entry_d b a j) ∧ Rd_entry_d a y G) ∧
        ∃ sm : Spred_d I b F Q L, Spred_s1map_d I b L l C g sm.1 hi.1 := by
  have ty := ja_value_trans_l K ly
  have tr := ja_value_trans_l K lh
  obtain_dep ⟨p,py,pick⟩ := r.window_receiver_l Z oa ly hw ob lh amen yh q th
  refine ⟨p,py,?_⟩
  intro c' X' U' R' j' B' sx f tx pr ba
  obtain_dep ⟨W,m,L,wh,tw,same,image,sub,basic⟩ := pick sx f tx pr
  obtain_dep ⟨F,Q,M₀,g,tf,_,emb,bij,_⟩ := spred_s1sub_collapse_l Z hw tr hi sub basic
  have closed := spred_s1_rud_closed_l I k emb tf tr amen
  obtain_dep ⟨b,L',l',C',sm,hi',lift⟩ := emb
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 hi hi'
  have agree := (f.s0_l I).window_extend_l Z sx lo sm hi (lift.s0_l I) tx ty tf bij same
  have bx := lift.inject.1.input_mem_of_pairMember (agree _ _ ba)
  have ah := lift.inject.1.output_mem_of_pairMember (agree _ _ ba)
  obtain_dep ⟨e,N,src⟩ := spred_exists_l I Z ⟨B',bx⟩ (tf B' bx)
  obtain_dep ⟨d',S',dst⟩ := spred_exists_l I Z ⟨A,ah⟩ (tr A ah)
  have orig : Spred_s1_emb_d I F B' H A g :=
    ⟨e,N,d',S',src,dst,lift.window_static_l Z sm hi tf tr (agree _ _ ba) src dst⟩
  obtain_dep ⟨γ,og,lf⟩ := spred_sigma1_condensation_l I Z hw tf ob lh orig
  have low := spred_sigma1_height_l I Z og ob lf lh orig
  obtain_dep ⟨w,_,wt⟩ := bij.2 t tw
  refine ⟨γ,F,Q,b,L',g,og,low,lf,closed,?_,agree,⟨w,wt⟩,
    fun _ y xy => (image y).mp (bij.1.1.output_mem_of_pairMember xy),sm,lift⟩
  intro x xx
  obtain_dep ⟨y,_,xy⟩ := f.inject.1.2.2 x xx
  exact lift.inject.1.input_mem_of_pairMember (agree _ _ xy)

end YesMetaZFC.SetTheory.InnerModel
