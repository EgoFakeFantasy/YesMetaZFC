import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowInverse

/-! # 低谓词缺口逼出真实闭壳覆盖或窄基逃逸

降壳的高度未变时，无需使闭壳等于整个源层，也无需证明新旧主码
全同。固定每个低序数，便让整个 η 落入由严格更小种子生成的闭壳。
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


theoremₛ dj_window_amen_probe_l {z} (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d A α X) (src : Spred_d I c X U V) (amen : Ra_closed_d U X)
    (sub : M.MemberSubset β X) (query : Ra_s1_subset_d I ω c X β z) :
    ∃ u a i s, M.mem u X ∧ M.mem a X ∧ M.mem i X ∧ M.mem s X ∧
      ∀ x, M.mem x z ↔ M.mem x β ∧ Dj_cut_probe_d k X U x u a i s := by
  obtain_dep ⟨a,n,F,r,b,s,u,i,ha,bw,fs,ux,iw,read⟩ := query
  obtain ⟨ax,ix,sx⟩ := dj_sigma_slots_l Z hw oa lx ux ha iw bw fs
  refine ⟨u,a,i,s,ux,ax,ix,sx,?_⟩
  intro x
  rw [read x]
  refine and_congr_right fun xb => ?_
  rw [dj_amen_cert_l Z hw oa lx src amen ha ax ux iw (sub x xb)]
  constructor
  · rintro ⟨B,D,S,W,h⟩
    exact ⟨B.val,B.property,D.val,D.property,S.val,S.property,W.val,W.property,h⟩
  rintro ⟨B,bx,D,dx,S,sx,W,wx,h⟩
  exact ⟨⟨B,bx⟩,⟨D,dx⟩,⟨S,sx⟩,⟨W,wx⟩,h⟩

theoremₛ dj_window_fiber_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
    (sy : Spred_d I d Y V S) (amen : Ra_closed_d V Y) (ay : M.mem A Y) (ey : M.mem η Y)
    (lim : M.IsLimitOrdinal η) (le : Dj_window_domain_d A η E) (rel : M.IsSetRelationOn I A η)
    (ze : M.mem ζ η) (inc : M.MemberSubset E Y)
    (num : ∀ x, M.mem x E → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f x ζ)
    (be : M.mem β η) (query : Ra_s1_subset_d I ω d Y β D) (miss : ¬ M.mem D E)
    (inv : ∀ {b X B U c R j ν}, M.IsOrdinal b → Ja_value_d B b X →
      Ra_closed_d U X → Ra_height_d ν X → M.IsLimitOrdinal ν →
      ∀ sx : Spred_d I c X U R, Spred_s1map_d I c R d S j sx.1 sy.1 →
      Rd_entry_d B A j → Ra_column_amen_d X U ν → Ja_member_d B U) :
    (∃ σ p T r L H, M.mem σ η ∧ M.mem ζ σ ∧ M.mem β σ ∧ M.mem p Y ∧
      (∀ x, M.mem x T ↔ M.mem x σ ∨ x = p) ∧ M.IsOrdinal r ∧ Ra_order_value_d A r Y L ∧
      Ra_sw_hull_d k ω V Y L T H ∧ M.MemberSubset η H) ∨
      ∃ Q W, M.mem Q E ∧ M.IsSetRelationOn I Q ζ ∧ Ja_member_d Q D ∧
        Ja_member_d Q W ∧ M.MemberSubset W ζ ∧ ¬ M.mem W E := by
  have ty := ja_value_trans_l K ly
  obtain_dep ⟨u,a,i,s,uy,ay',iy,sy',probe⟩ :=
    dj_window_amen_probe_l Z hw oa ly sy amen (ty β (ty η ey β be)) query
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
  have cl := (ja_value_closed_l K oa ly).1
  have pack {x y} (xy : M.mem x Y) (yy : M.mem y Y) :
      ∃ t, M.mem t Y ∧ KPair_d M t x y := by
    obtain_dep ⟨t,tag⟩ := I.total x y
    exact ⟨t,cl .opair x y x xy yy xy t (rd_opair_value_l Z.1 tag),tag⟩
  obtain_dep ⟨P,py,tagP⟩ := pack uy ay'
  obtain_dep ⟨Q,qy,tagQ⟩ := pack iy sy'
  obtain_dep ⟨T,ty',tagT⟩ := pack py qy
  obtain_dep ⟨U,uv,tagU⟩ := pack ey ty'
  obtain_dep ⟨G,gy,tagG⟩ := pack ay uv
  obtain_dep ⟨J,r,L,H,b,X,B,V',c,R,j,p,w,ν,seed,orr,order,hull,ob,_,lx,closed,bij,
      ht,ln,col,sx,f,_,fix,_,_,ba,uu⟩ :=
    dj_window_primary_l Z hw oa ly ay sy amen os.transitive
      (ty σ (ty η ey σ se)) gy tagG
  have tx := ja_value_trans_l K lx
  have g := f.s0_l I
  obtain_dep ⟨γ,_,ee,tt,_⟩ := g.kpair_preimage_l k sx sy tx ty uu tagU
  obtain_dep ⟨_,_,pp,qq,_⟩ := g.kpair_preimage_l k sx sy tx ty tt tagT
  obtain_dep ⟨v,l,vu,la,_⟩ := g.kpair_preimage_l k sx sy tx ty pp tagP
  obtain_dep ⟨m,z,mi,zs',_⟩ := g.kpair_preimage_l k sx sy tx ty qq tagQ
  have low x (xz : M.mem x ζ) := fix x (os.transitive ζ zs x xz)
  have hu := inv ob lx closed ht ln sx f ba col
  rcases f.window_alternatives_l Z sx sy ob lx hu ty lim.1 ee (fix ζ zs)
      low le rel ba ze inc num be (fix β bs) vu la mi zs' probe miss with
    ⟨eq,_⟩ | ⟨_,_,Q',W,qe,rq,_,dq,wq,sub,bad⟩
  · subst γ
    have numbered ξ (xe : M.mem ξ η) : ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f ξ ζ := by
      obtain_dep ⟨a,ae,h⟩ := num ξ (le.low ξ xe)
      exact ⟨a,inc a ae,h⟩
    have pts := (f.window_fixed_l Z sx sy tx ty closed.1 lim.1 ee (fix ζ zs) low numbered).2
    exact .inl ⟨σ,G,J,r,L,H,se,zs,bs,gy,seed,orr,order,hull,
      fun x xe => bij.1.1.output_mem_of_pairMember (pts x xe)⟩
  exact .inr ⟨Q',W,qe,rq,dq,wq,sub,bad⟩

end YesMetaZFC.SetTheory.InnerModel
