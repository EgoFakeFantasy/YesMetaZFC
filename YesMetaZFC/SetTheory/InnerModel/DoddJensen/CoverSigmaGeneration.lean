import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTruthSlice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetHull

/-! # 低处有 Σ₁ 漏项时的前驱层生成

Jensen 的第一核高度论证，这里只要求一个低位 Σ₁ 查询缺失，
而允许非空二元关系谓词。先将参数合并，坍塌固定整个关系；
若核高度下降，则同一查询的截面已由较大层内的一张有限真值表给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 不要求 α 极限、结构可容许或程序码外部标准。s 可大于查询的界或谓词的支撑。 -/
theoremₛ dj_sigma_generated_l {ω R α X c E κ s β W}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
    (pred : ∀ x, M.mem x R → ∃ i, M.mem i κ ∧ ∃ l, M.mem l κ ∧ KPair_d M x i l)
    (src : Spred_d I c X R E) (os : M.IsOrdinal s) (ss : M.MemberSubset s X)
    (ws : M.MemberSubset ω s) (ks : M.MemberSubset κ s) (bs : M.mem β s)
    (miss : ¬ M.mem W X) (query : Ra_s1_subset_d I ω c X β W) :
    ∃ u, Ra_generated_d k ω R X s u := by
  have tr := ja_value_trans_l K lx
  have sub := os.transitive β bs
  obtain_dep ⟨p,_,_,px,a,n,F,r,i,iw,e,ew,he,ha,spec⟩ :=
    ja_s1_one_param_l Z hw oa lx src (fun _ _ => Iff.rfl) (fun x h => ss x (sub x h)) query
  obtain_dep ⟨H,B,D,j,b,h⟩ := ra_c1_exists_l Z hw oa lx src os.transitive ss px
  obtain_dep ⟨u,d,S,γ,L,T,dst,f,up,add,og,ord,gen⟩ := h.generated_l Z hw oa lx src
  obtain ⟨ob,lb,ba⟩ := h.level
  have tb := ja_value_trans_l K lb
  have sf := f.s0_l I
  have pair {x} (xr : M.mem x R) : Rd_entry_d x x j := by
    obtain_dep ⟨_,ik,_,lk,tag⟩ := pred x xr
    exact sf.low_pair_l Z dst src tb tr h.fixed (ja_value_closed_l K ob lb).1 (ks _ ik) (ks _ lk) tag
  have dr : D = R := by
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro xd
      obtain_dep ⟨y,_,xy⟩ := f.inject.1.2.2 x (dst.2.1 x xd)
      have yr := (sf.pred_l k dst src xy).mp xd
      exact (f.inject.2 x y y xy (pair yr)).symm ▸ yr
    · intro xr
      exact (sf.pred_l k dst src (pair xr)).mpr xr
  subst D
  have bX : B = X := by
    rcases KP.ordinal_trichotomy_l k ob oa with eba | lt | lt
    · exact ja_value_unique_l K (eba ▸ lb) lx
    · exfalso
      have bx := ja_value_mem_l K lt lb lx
      have cut : Ra_cut_d R B R := ra_cut_iff_l.mpr fun x =>
        ⟨fun u => ⟨dst.2.1 x u,u⟩,And.right⟩
      have sx := ja_rel_mem_l Z oa lx bx ((ja_value_closed_l K oa lx).2 B bx R cut) dst
      obtain_dep ⟨V,cl,inc,fix⟩ := h.fixed_rud_l Z hw oa lx src os.transitive
      have nt : M.MemberSubset ω V := fun y hy => inc y (ws y hy)
      have aa := fix a (rd_sformula_mem_l Z hw cl nt ha.1)
      have ii := h.fixed i (ws i iw)
      have ee := h.fixed e (ws e ew)
      have low : M.MemberSubset β B := fun x hx => f.inject.1.input_mem_of_pairMember (h.fixed x (sub x hx))
      have empty := Structure.IsSequenceOfLength.empty I he
      have fn : M.IsSetFunctionFromTo I e e B := ⟨empty.2.1,empty.2.2,fun x hx => (he x hx).elim⟩
      obtain_dep ⟨C,cx,read⟩ := dj_truth_slice_l Z hw oa lx bx sx
        (f.inject.1.output_mem_of_pairMember aa) dst.1 (f.inject.1.input_mem_of_pairMember up)
        iw ha.1 ew fn (ss β bs) low
      have eq : C = W := Z.1.eq_of_same_members C W fun x =>
        (read x).trans ((and_congr_right fun xb => f.native_truth_l Z hw ob oa lb lx dst src
          (h.fixed x (sub x xb)) up aa ii ee ha iw).trans (spec x).symm)
      exact miss (eq ▸ cx)
    · exact (KP.mem_irrefl_d k α (ba α lt)).elim
  subst B
  have cut : Ra_cut_d R X R := ra_cut_iff_l.mpr fun x =>
    ⟨fun h => ⟨src.2.1 x h,h⟩,And.right⟩
  exact ⟨u,R,γ,L,T,cut,og,ord,add,gen⟩

end YesMetaZFC.SetTheory.InnerModel
