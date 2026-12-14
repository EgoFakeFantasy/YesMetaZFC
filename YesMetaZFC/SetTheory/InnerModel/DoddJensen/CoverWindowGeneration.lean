import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowAlternatives
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreGeneration

/-! # 大基谓词下的实际低壳

将原基、窗口高度和四个程序槽作为一个参数留在 Σ₁ 壳内。
坍塌的基谓词 B 是该参数第一投影的原像，而非先验等于 A。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Spred_s0map_d.window_base_l
    (sx : Spred_d I c X B R) (sy : Spred_d I d Y A S)
    (h : Spred_s0map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (qa : Rd_entry_d Q A j) : Rd_entry_d B A j := by
  have eq : B = Q := by
    apply Z.1.eq_of_same_members
    intro x
    have check (xx : M.mem x X) : M.mem x B ↔ M.mem x Q := by
      obtain_dep ⟨y,_,xy⟩ := h.inject.1.2.2 x xx
      exact (h.pred_l k sx sy xy).trans (h.mem_l k sx sy xy qa).symm
    exact ⟨fun xb => (check (sx.2.1 x xb)).mp xb,
      fun xq => (check (tx Q (h.inject.1.input_mem_of_pairMember qa) x xq)).mpr xq⟩
  exact eq.symm ▸ qa

theoremₛ dj_window_hull_l {σ}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (sy : Spred_d I d Y A S) (ay : M.mem A Y) (ey : M.mem η Y)
    (oe : M.IsOrdinal η) (se : M.mem σ η)
    (uy : M.mem u Y) (ay' : M.mem a Y) (iy : M.mem i Y) (ry : M.mem s Y) :
    ∃ b X B c R j p γ v l m w, M.IsOrdinal b ∧ M.MemberSubset b α ∧ Ja_value_d B b X ∧
      Ra_generated_d k ω B X σ p ∧ M.mem p X ∧
      ∃ sx : Spred_d I c X B R, Spred_s1map_d I c R d S j sx.1 sy.1 ∧
        (∀ z, M.mem z σ → Rd_entry_d z z j) ∧ Rd_entry_d B A j ∧ Rd_entry_d γ η j ∧
        Rd_entry_d v u j ∧ Rd_entry_d l a j ∧ Rd_entry_d m i j ∧ Rd_entry_d w s j := by
  have ty := ja_value_trans_l K ly
  have cl := (ja_value_closed_l K oa ly).1
  have pack {x y} (xy : M.mem x Y) (yy : M.mem y Y) :
      ∃ t, M.mem t Y ∧ KPair_d M t x y := by
    obtain_dep ⟨t,tag⟩ := I.total x y
    exact ⟨t,cl .opair x y x xy yy xy t (rd_opair_value_l Z.1 tag),tag⟩
  obtain_dep ⟨P,py,tagP⟩ := pack uy ay'
  obtain_dep ⟨Q,qy,tagQ⟩ := pack iy ry
  obtain_dep ⟨T,ty',tagT⟩ := pack py qy
  obtain_dep ⟨U,uv,tagU⟩ := pack ey ty'
  obtain_dep ⟨G,gy,tagG⟩ := pack ay uv
  obtain_dep ⟨H,X,B,j,b,h⟩ := ra_c1_exists_l Z hw oa ly sy (oe.mem se).transitive
    (ty σ (ty η ey σ se)) gy
  obtain_dep ⟨p,c,R,r,V,W,sx,f,pg,seed,orr,order,hull⟩ := h.generated_l Z hw oa ly sy
  obtain ⟨ob,level,low⟩ := h.level
  have tx := ja_value_trans_l K level
  have g := f.s0_l I
  obtain_dep ⟨_,_,qa,uu,_⟩ := g.kpair_preimage_l k sx sy tx ty pg tagG
  obtain_dep ⟨γ,_,ee,tt,_⟩ := g.kpair_preimage_l k sx sy tx ty uu tagU
  obtain_dep ⟨_,_,pp,qq,_⟩ := g.kpair_preimage_l k sx sy tx ty tt tagT
  obtain_dep ⟨v,l,vu,la,_⟩ := g.kpair_preimage_l k sx sy tx ty pp tagP
  obtain_dep ⟨m,w,mi,ws,_⟩ := g.kpair_preimage_l k sx sy tx ty qq tagQ
  have cut : Ra_cut_d B X B := ⟨fun z zb => ⟨sx.2.1 z zb,zb⟩,fun _ _ zb => zb⟩
  exact ⟨b,X,B,c,R,j,p,γ,v,l,m,w,ob,low,level,⟨B,r,V,W,cut,orr,order,seed,hull⟩,
    f.inject.1.input_mem_of_pairMember pg,sx,f,h.fixed,g.window_base_l Z sx sy tx qa,ee,vu,la,mi,ws⟩

/-! # 首投影下降给出真低生成或小谓词逃逸

无需假设大基谓词在 κ² 上，亦无需把凝聚后的基谓词先验识别为原基。
-/

theoremₛ dj_window_generation_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (sy : Spred_d I d Y A S) (ay : M.mem A Y) (ey : M.mem η Y)
    (lim : M.IsLimitOrdinal η) (le : Dj_window_domain_d A η E) (rel : M.IsSetRelationOn I A η)
    (ze : M.mem ζ η) (inc : M.MemberSubset E Y)
    (num : ∀ x, M.mem x E → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f x ζ)
    (be : M.mem β η) (query : Ra_s1_subset_d I ω d Y β D) (miss : ¬ M.mem D Y) :
    (∃ σ p, M.mem σ η ∧ M.mem ζ σ ∧ M.mem β σ ∧ M.mem p Y ∧ Ra_generated_d k ω A Y σ p) ∨
      ∃ Q W, M.mem Q E ∧ M.IsSetRelationOn I Q ζ ∧ Ja_member_d Q D ∧
        Ja_member_d Q W ∧ M.MemberSubset W ζ ∧ ¬ M.mem W E := by
  have ty := ja_value_trans_l K ly
  obtain_dep ⟨u,a,i,s,uy,ay',iy,sy',probe⟩ :=
    dj_cut_probe_l Z hw oa ly sy (ty β (ty η ey β be)) query
  have bound : ∃ t, M.mem t η ∧ (M.mem ζ t ∨ ζ = t) ∧ (M.mem β t ∨ β = t) := by
    rcases lim.1.compare_eq_l Z.1 ze be with e | h | h
    · exact ⟨ζ,ze,.inr rfl,.inr e.symm⟩
    · exact ⟨β,be,.inl h,.inr rfl⟩
    · exact ⟨ζ,ze,.inr rfl,.inl h⟩
  obtain_dep ⟨t,te,zt,bt⟩ := bound
  obtain_dep ⟨σ,os,step⟩ := KP.ordinal_successor_l k (lim.1.mem te)
  have se := oc_succ_in_lim_l k lim te step
  have zs := (step ζ).mpr (zt.elim Or.inl fun h => .inr (fun x => Iff.of_eq (congrArg (M.mem x) h)))
  have bs := (step β).mpr (bt.elim Or.inl fun h => .inr (fun x => Iff.of_eq (congrArg (M.mem x) h)))
  obtain_dep ⟨b,X,B,c,R,j,p,γ,v,l,m,w,ob,low,lx,gen,px,sx,h,fix,ba,ee,vu,la,mi,ws⟩ :=
    dj_window_hull_l Z hw oa ly sy ay ey lim.1 se uy ay' iy sy'
  have hb : Ja_member_d B B := ⟨b,X,ob,lx,h.inject.1.input_mem_of_pairMember ba⟩
  rcases h.window_alternatives_l Z sx sy ob lx hb ty lim.1 ee (fix ζ zs)
      (fun x xz => fix x (os.transitive ζ zs x xz)) le rel ba ze inc num be (fix β bs)
      vu la mi ws probe (fun de => miss (inc D de)) with
    ⟨_,eq⟩ | ⟨_,_,Q,W,qe,rq,_,dq,wq,sub,bad⟩
  · subst B
    have high : b = α := by
      rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | lt
      · exact eq
      · have ini : Dj_initial_d X A Y A := ⟨b,α,ob,oa,low,lx,ly,
          ⟨fun x xa => ⟨sx.2.1 x xa,xa⟩,fun _ _ xa => xa⟩⟩
        have tx := ja_value_trans_l K lx
        have read x : M.mem x D ↔ M.mem x β ∧ Dj_cut_probe_d k X A x v l m w := by
          rw [probe x]
          exact and_congr_right fun xb =>
            (h.probe_l Z sx sy tx ty (fix x (os.transitive β bs x xb)) vu la mi ws).symm
        exact (miss (ini.probe_mem_l Z (ja_value_mem_l K lt lx ly)
          (h.inject.1.input_mem_of_pairMember (fix β bs)) (h.inject.1.input_mem_of_pairMember vu)
          (h.inject.1.input_mem_of_pairMember la) (h.inject.1.input_mem_of_pairMember mi)
          (h.inject.1.input_mem_of_pairMember ws) read)).elim
      exact (KP.mem_irrefl_d k α (low α lt)).elim
    have same := ja_value_unique_l K (high ▸ lx) ly
    subst X
    exact .inl ⟨σ,p,se,zs,bs,px,gen⟩
  exact .inr ⟨Q,W,qe,rq,dq,wq,sub,bad⟩

end YesMetaZFC.SetTheory.InnerModel
