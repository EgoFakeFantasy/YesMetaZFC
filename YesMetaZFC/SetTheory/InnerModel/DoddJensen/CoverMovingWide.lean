import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMovingReservoir
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverEnvelopeLift

/-! # 两种子壳上的实际长扩张及完整片段同像

先对整个 Hτᴷ 预留长图，再降到小谓词的原像。两条宽度路线使用相同的
最终壳：K 后继情形使用行投影，强极限情形使用 K 中的可数集包络。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ X D₀ t T T₁ : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ X)
  (no : ¬ Im_measurable_d Z) (extra : M.CardinalLessOrEqual I D₀ μ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)
local_alias "J" => kp_pair_l l
local_alias "τ₀" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : D.Domain)
local_alias "count" => (∀ ⦃U⦄, M.MemberSubset U δ → M.CardinalLessOrEqual I U ω →
    ∃ V i, M.MemberSubset U V ∧ M.MemberSubset V δ ∧ M.mem i μ ∧
      Dj_small_d k ω i V ∧ Dj_hered_d k ω δ V)
include hw inf wm hd bad no extra

private theoremₛ dj_move_outer_l :
    ∃ D₁, M.CardinalLessOrEqual I D₁ μ ∧ M.MemberSubset D₀ D₁ ∧
      ∀ ⦃κ η B j A Φ⦄, Dj_lift_d k ω μ δ κ τ η B j A Φ →
        dj_row_formula_l ∈ Φ → (∀ y, M.mem y D₁ → ∃ x, Rd_entry_d x y j) →
        Lr_wide_d ω κ → (D.IsHartogsNumber J τ₀ d → Lr_wide_d ω η) →
        ((∃ v : D.Domain, D.IsHartogsNumber J d v ∧ M.mem v.val κ ∧
          Dj_prior_d k ω v.val A ∧ Lr_wide_d ω v.val) ∨
         (D.IsStrongLimitCardinal J d ∧ Dj_prior_d k ω κ A ∧ count)) →
        ∀ ⦃E F r⦄, Dj_region_d k ω τ F → Rd_entry_d E F j → M.IsRestrictionOf I r j E →
          Dj_long_wf_d k ω κ r δ := by
  obtain_dep ⟨F,hf⟩ := ZF.h_exists_l J W (bad.cardinal_l Z hw inf.1.1)
  obtain_dep ⟨D₂,sm,sub,applyRow⟩ := bad.row_lift_l C hw inf wm hd no extra F.property
  have env : ∃ D₁, M.CardinalLessOrEqual I D₁ μ ∧ M.MemberSubset D₂ D₁ ∧
      ∀ ⦃κ η B j A Φ⦄, Dj_lift_d k ω μ δ κ τ η B j A Φ →
        dj_row_formula_l ∈ Φ → (∀ y, M.mem y D₁ → ∃ x, Rd_entry_d x y j) →
        Dj_prior_d k ω κ A → Lr_wide_d ω κ → (D.IsHartogsNumber J τ₀ d → Lr_wide_d ω η) →
        D.IsStrongLimitCardinal J d ∧ count →
        ∀ ⦃E r⦄, Rd_entry_d E F.val j → M.IsRestrictionOf I r j E → Dj_long_wf_d k ω κ r δ := by
    by_cases side : D.IsStrongLimitCardinal J d ∧ count
    · obtain_dep ⟨D₁,sz,cap,post⟩ := bad.envelope_lift_l C hw inf wm hd no sm F.property side.1 side.2
      exact ⟨D₁,sz,cap,fun _ _ _ _ _ _ g read hit pr wk we _ => post g read hit pr wk we⟩
    · exact ⟨D₂,sm,fun _ h => h,fun _ _ _ _ _ _ _ _ _ _ _ _ yes => (side yes).elim⟩
  obtain_dep ⟨D₁,sz,cap,post⟩ := env
  refine ⟨D₁,sz,fun y hy => cap y (sub y hy),?_⟩
  intro κ η B j A Φ g read hit wk we route E F' r reg ef res
  have same := Z.1.eq_of_same_members F' F.val fun x => (reg x).trans (dj_region_l Z hw hf x).symm
  subst F'
  rcases route with ⟨v,nd,vk,pr,wv⟩ | ⟨strong,pr,small⟩
  · exact applyRow g read (fun y hy => hit y (cap y hy)) nd vk pr wk wv we ef res
  · exact post g read hit pr wk we ⟨strong,small⟩ ef res

theoremₛ Dj_failure_d.double_reservoir_l (td : M.mem t δ)
    (seed : Dj_local_seed_d k ω t δ T) {c : D.Domain} (next : D.IsHartogsNumber J c d)
    (big : Dj_local_seed_d k ω δ c.val T₁) (Φ : List Lr_formula) :
    ∃ κ η B j A Q U S₀ P E F, Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S₀ P E F Φ ∧
      (∀ y, M.mem y X → ∃ x, Rd_entry_d x y j) ∧ (∀ y, M.mem y D₀ → ∃ x, Rd_entry_d x y j) ∧
      ¬ Dj_agree_d k ω κ Q A ∧
      ∃ R S L N a H Y r, Dj_moving_gap_d k ω δ κ η τ c.val j R S L N a H Y ∧
        Dj_elementary_d k ω L N j ∧
        (∀ x, Dj_hered_d k ω c.val x → M.mem x N) ∧
        (c.val = τ → E = L ∧ F = N ∧ Dj_region_d k ω τ N) ∧
        M.mem η a ∧ M.mem L H ∧ M.IsRestrictionOf I r j L ∧ Dj_frame_d k κ L δ N r ∧
        Dj_directed_d κ δ r ∧
        ((D.IsHartogsNumber J τ₀ d → Lr_wide_d ω η) →
        ((∃ v : D.Domain, D.IsHartogsNumber J d v ∧ M.mem v.val κ ∧
          Dj_prior_d k ω v.val A ∧ Lr_wide_d ω v.val) ∨
         (D.IsStrongLimitCardinal J d ∧ Dj_prior_d k ω κ A ∧ count)) →
        Dj_long_wf_d k ω κ r δ ∧
        ∃ G V W' m, Dj_pool_d H κ H G ∧ Dj_real_d k κ L δ δ N r H G V W' ∧
          Dj_choice_d κ L G ∧ Dj_principal_d κ δ H G V W' m ∧ Dj_bounded_map_d H V m ∧
          Ra_cofinal_d V m ∧ Dj_frame_d k κ H δ V m ∧ Rd_entry_d R S m ∧
          (∀ y, M.mem y V → Ra_bounded_d δ y → M.mem y N) ∧
          (∀ x y, M.mem x H → Ra_bounded_d κ x → Rd_entry_d x y j → Rd_entry_d x y m) ∧
          (c.val = τ → Rd_entry_d η τ m ∧ Rd_entry_d L N m ∧ M.mem N V ∧
            ∀ x y, M.mem x L → Rd_entry_d x y j → Rd_entry_d x y m)) := by
  obtain_dep ⟨D₁,sm,sub,ready⟩ := dj_move_outer_l C hw inf wm hd bad no extra
  obtain_dep ⟨κ,η,B,j,A,Q,U,S₀,P,E,F,h,cover,hit,miss,R,S,L,N,a,H,Y,s,elem,land,full⟩ :=
    bad.double_seed_l C hw inf wm hd no sm td seed next big (dj_row_formula_l :: Φ)
  have g := h.toDj_lift_d
  have ct := bad.cardinal_l Z hw inf.1.1
  have ea := s.above_hull_l C hw ct g (fun _ q => q) s.gap (g.toLr_map_d.src_l g.image) g.height
  have lh := ja_value_mem_l (ZF.models_kpi_l Z) ea s.source s.gap.level
  obtain_dep ⟨r,res,base,dir⟩ := s.frame_l C hw g elem
  have old := g.restrict_l (Ψ := Φ) (fun _ hy => List.mem_cons_of_mem _ hy)
  refine ⟨κ,η,B,j,A,Q,U,S₀,P,E,F,{ h with toDj_lift_d := old },cover,
    fun y hy => hit y (sub y hy),miss,R,S,L,N,a,H,Y,r,s,elem,land,full,ea,lh,res,base,dir,?_⟩
  intro we route
  obtainₛ u,ur := ⟪j ↾ E⟫ using I
  have outer := ready g (List.mem_cons_self ..) hit h.wide we route h.targetPart h.part ur
  have dt := bad.successor_below_l C hw inf hd
  have wt := bad.ordinal.transitive δ dt ω ((hd.2 ω (hw.isOrdinal k)).mpr inf.2)
  have wf : Dj_long_wf_d k ω κ r δ := by
    apply outer.subgraph_l C (dj_core_ordinal_l Z κ g.limit.1) hw
    intro x y xy
    obtain ⟨xl,xj⟩ := (res.2 x y).mp xy
    have yn := (g.toLr_map_d.mem_l Z hw xj s.image).mp xl
    have hy := ((s.upperPred.2.1.predicate_part_l C hw wt ct dt s.target s.upperPred.1 y).mp yn).1
    exact (ur.2 x y).mpr ⟨(g.toLr_map_d.mem_l Z hw xj h.part).mpr ((h.targetPart y).mpr hy),xj⟩
  obtain_dep ⟨G,V,W',m,pool,real,choice,main,lift,co,fr,rs,back,agree⟩ :=
    s.reservoir_l C hw g res base wf hd.1
  refine ⟨wf,G,V,W',m,pool,real,choice,main,lift,co,fr,rs,back,agree,?_⟩
  intro eq
  have nc : D.IsHartogsNumber J τ₀ d := (show c = τ₀ from Subtype.ext eq) ▸ next
  have cn := s.upperPred.2.1.jensen_l Z hw bad.ordinal s.target
  have reg := (full eq).2.2
  have incl := ja_value_trans_l (ZF.models_kpi_l Z) s.gap.level L lh
  have num := g.top_rows_l Z hw nc rfl s.image reg s.gap incl s.height
  obtain ⟨_,et,ln,nv,_⟩ := g.numbered_ceiling_l Z hw ct s.gap s.source s.image cn lift agree
    inf bad cover num (d := d) rfl ea fr rs s.upperPred.2.1 s.target
  exact ⟨et,ln,nv,g.top_image_l Z hw nc rfl s.image reg s.gap incl cn lift agree⟩

end YesMetaZFC.SetTheory.InnerModel
