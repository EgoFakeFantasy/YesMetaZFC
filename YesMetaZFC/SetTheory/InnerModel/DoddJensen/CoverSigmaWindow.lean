import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaIdentity

/-! # Σ₁ 扩层的 δ、δ² 小码不逃逸

坍塌层不预设共尾性。先取恒等代表与任意项的实际成员矩阵，在旧目标层
读出一元列。再在同一谓词的两层之间选取有界单射编码和解码。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ H G X δ Y j T F g S : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (s : Dj_real_d k κ X δ δ Y j H G T F) (gg : M.mem g G)
  (coords : ∀ ξ, M.mem ξ δ → Dj_realize_d F g ξ ξ)
include s gg coords

theoremₛ Dj_real_d.id_landing_l (ty : M.TransitiveSet Y) (cl : Rd_closed_d Y)
    {u} (ut : M.mem u T) (ud : M.MemberSubset u δ) : M.mem u Y := by
  obtain_dep ⟨x,xu⟩ := s.onto_l Z ut
  obtain_dep ⟨R,S,rs,high,read⟩ := s.square_matrix_l Z (s.member _ _ gg x.member)
  have sy := s.inject.1.output_mem_of_pairMember rs
  have xy := ty δ (s.inject.1.output_mem_of_pairMember s.move) x.pt x.index
  apply cl .fiber S x.pt S sy xy sy u
  intro ξ
  by_cases xd : M.mem ξ δ
  · apply s.matrix_l Z (x := ⟨g,ξ,gg,xd⟩) (coords ξ xd) xu rs
    intro l i b a lb ia
    have fg := s.functions _ gg
    have fx := s.functions _ x.member
    exact (read l (fg.bound_l lb).1 i (fx.bound_l ia).1).trans (dj_apply_iff_l fg fx lb ia M.mem)
  · exact iff_of_false (fun hu => xd (ud ξ hu)) (fun hi => xd (high ξ x.pt hi))

theoremₛ Dj_real_d.sigma_landing_l (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal δ)
    (host : Ra_level_d S Y) (level : Ra_level_d S T) :
    ∀ u, M.mem u T → Ra_bounded_d δ u → M.mem u Y := by
  obtain_dep ⟨a,oa,ly⟩ := host
  obtain_dep ⟨b,ob,lt⟩ := level
  have land {x} (xt : M.mem x T) :=
    s.id_landing_l Z gg coords (ja_value_trans_l K ly) (ja_value_closed_l K oa ly).1 xt
  intro u ut bd
  by_cases gt : M.mem b a
  · exact ja_value_mono_l K (oa.transitive _ gt) lt ly _ ut
  have sub : M.MemberSubset Y T := by
    rcases KP.ordinal_trichotomy_l k oa ob with eq | lt' | no
    · exact ja_value_mono_l K (fun _ h => eq ▸ h) ly lt
    · exact ja_value_mono_l K (ob.transitive _ lt') ly lt
    · exact (gt no).elim
  have dy := s.inject.1.output_mem_of_pairMember s.move
  obtain_dep ⟨Q,f,qy,fy,sq,inj⟩ := ja_square_into_l Z hw oa ly ld dy
  rcases (ra_bounded_iff_l sq).mp bd with low | uq
  · exact land ut low
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases u (fun _ => f),fun _ => f⟩
  have read i : φ.denote ρ i ↔ ∃ z, M.mem z u ∧ Rd_entry_d z i f := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨D,dt,im⟩ := ja_separation_l Z ob lt (sub _ dy) φ ρ (Fin.cases ut (fun _ => sub _ fy))
  have old := land dt (fun i hi => ((im i).mp hi).1)
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let η : Env M 2 := ⟨Fin.cases D (fun _ => f),fun _ => f⟩
  have law z : ψ.denote η z ↔ ∃ i, M.mem i D ∧ Rd_entry_d z i f := by
    simp only [ψ,schema_read,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨V,vy,cut⟩ := ja_separation_l Z oa ly qy ψ η (Fin.cases old (fun _ => fy))
  suffices V = u by exact this ▸ vy
  apply Z.1.eq_of_same_members
  intro z
  constructor
  · intro zv
    obtain_dep ⟨i,id,zi⟩ := (law z).mp ((cut z).mp zv).2
    obtain_dep ⟨w,wu,wi⟩ := (read i).mp ((im i).mp id).2
    exact inj.2 _ _ _ wi zi ▸ wu
  · intro zu
    obtain_dep ⟨i,id,zi⟩ := inj.1.2.2 z (uq z zu)
    exact (cut z).mpr ⟨uq z zu,(law z).mpr ⟨i,(im i).mpr ⟨id,(read i).mpr ⟨z,zu,zi⟩⟩,zi⟩⟩

end YesMetaZFC.SetTheory.InnerModel

/-! ## 首缺口上程序长幂的整体验收

从同一指标层 L → N 的实际 κ 到 δ 长幂良基性出发，不再附加新库存的
良基性、投影、常值图域、目标层表示、逐小码同像或全体目标码的回收假设。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ j R S α X c E η L Y N : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_first_gap_d.sigma_window_l (hw : M.IsOmega ω)
    (ke : M.mem κ η) (wk : M.MemberSubset ω κ)
    (le : M.IsLimitOrdinal η) (rel : M.IsSetRelationOn I R κ)
    (gap : Ra_first_gap_d R η L α X Y)
    (src : Spred_d I c X R E) (no : ∀ s, M.mem s η → ∀ p, ¬ Ra_generated_d k ω R X s p)
    (ll : Ja_value_d R η L) (lim : M.IsLimitOrdinal κ)
    (s : Dj_frame_d k κ L δ N j) (kd : M.mem κ δ)
    (wf : Dj_long_wf_d k ω κ j δ) (cr : Dj_core_d k ω R)
    (ld : M.IsLimitOrdinal δ) (ln : Ra_level_d S N) (rs : Rd_entry_d R S j) :
    ∃ G T F m, Dj_sigma_pool_d k ω κ c X G ∧ Dj_real_d k κ L δ δ N j X G T F ∧
      Dj_choice_d κ L G ∧ Dj_principal_d κ δ X G T F m ∧ Dj_bounded_map_d X T m ∧
      Dj_frame_d k κ X δ T m ∧ Rd_entry_d R S m ∧
      (∀ u v, M.mem u X → Ra_bounded_d κ u → Rd_entry_d u v j → Rd_entry_d u v m) ∧
      (∀ u, M.mem u T → Ra_bounded_d δ u → M.mem u N) ∧ Ra_level_d S T ∧
      ∃ d V, ∃ dst : Spred_d I d T S V, Spred_s1map_d I c E d V m src.1 dst.1 := by
  have cx := cr.jensen_l Z hw gap.ordinal gap.level
  obtain_dep ⟨G,T,F,m,pool,real,choice,main,lift⟩ :=
    gap.sigma_extender_l C hw ke wk le rel src no ll lim s kd wf cx cr
  have inc := ja_value_mono_l K gap.above ll gap.level
  have kx := inc _ (s.inject.1.input_mem_of_pairMember s.move)
  obtain_dep ⟨frame,agree,g,gg,coords⟩ :=
    real.sigma_code_l Z main choice hw gap.ordinal gap.level src pool kx lim.1 ld.1
  have bound : Ra_bounded_d κ R := .inr (by
    intro x xr
    obtain_dep ⟨i,t,it⟩ := rel.1 x xr
    have ht := rel.2 i t ⟨x,it,xr⟩
    exact ⟨i,ht.1,t,ht.2,it⟩)
  have sv := agree R S (inc _ (s.inject.1.input_mem_of_pairMember rs)) bound rs
  obtain_dep ⟨d,V,dst⟩ := spred_exists_l I Z ⟨δ,(main.1.bound_l frame.move).2⟩
    ((real.trans_l Z) _ (main.1.bound_l sv).2)
  have level := real.sigma_level_l Z hw gap.ordinal gap.level src pool
    ((ja_value_trans_l K gap.level) _ kx) choice main sv dst
  exact ⟨G,T,F,m,pool,real,choice,main,lift,frame,sv,agree,
    real.sigma_landing_l Z gg coords hw ld ln level,level,d,V,dst,
    real.pred_elementary_l Z gap.level src choice main sv dst⟩

end YesMetaZFC.SetTheory.InnerModel
