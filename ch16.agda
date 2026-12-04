{-# OPTIONS --without-K #-}
module ch16 where

open import ch15 public

-- 16.1 Counting in type theory

-- Definition 16.1.1
count : (A : Set ℓ) → Set _
count A = Σ ℕ (λ k → Fin k ≃ A)

-- Example 16.1.2
count-Fin : (k : ℕ) → count (Fin k)
count-Fin k = k , (id , is-equiv-id (Fin k))

count-equiv : {A : Set ℓ} {B : Set ℓ₁} → A ≃ B → count A → count B
count-equiv e (k , f) = k , concat-≃ f e

-- Example 16.1.3
count-zero-iff-empty : {A : Set ℓ} → (c : count A) → (proj₁ c ≡ 0ℕ) ↔ ¬ A
count-zero-iff-empty (k , (f , (_ , (r , _)))) =
  (λ { refl a → r a }) , λ na → empty-Fin-zero k (λ x → na (f x))
  where
    empty-Fin-zero : (n : ℕ) → ¬ (Fin n) → n ≡ 0ℕ
    empty-Fin-zero 0ℕ _ = refl
    empty-Fin-zero (succℕ n) ne = ex-falso (ne (inr *))

-- Example 16.1.4
count-1-to-contr : (A : Set ℓ) → (c : count A) → proj₁ c ≡ 1ℕ → is-contr A
count-1-to-contr A (.1ℕ , f) refl =
  is-contr-codomain-equiv (proj₁ f)
    (inr * , λ { (inl ()) ; (inr *) → refl }) (proj₂ f)

contr-to-count-1 : (A : Set ℓ) → (c : count A) → is-contr A → proj₁ c ≡ 1ℕ
contr-to-count-1 A (0ℕ , f) (a , xeqa) = ex-falso (proj₁ (proj₁ (proj₂ f)) a)
contr-to-count-1 A (succℕ 0ℕ , f) (a , xeqa) = refl
contr-to-count-1 A (succℕ (succℕ n) , e) (a , xeqa) =
  ex-falso (Fin-2+-not-contr n
    (is-contr-domain-equiv (proj₁ e) (a , xeqa) (proj₂ e)))

is-contr-to-count : {A : Set ℓ} → is-contr A → count A
is-contr-to-count (a , xeqa) =
  1ℕ , concat-≃ (𝟘-⊎ 𝟙)
    (inv-≃ ((λ x → *) ,
            (((λ u → a) , λ {* → refl}) ,
             ((λ z → a) , λ y → inv (xeqa y)))))

-- Example 16.1.5
empty-to-𝟘-equiv : {A : Set ℓ} → is-empty A → A ≃ 𝟘
empty-to-𝟘-equiv na = na , ((ex-falso , λ ()) , ((λ ()) , λ x → ex-falso (na x)))

prop-dec-to-count : (A : Set ℓ) → is-prop A → is-decidable A → count A
prop-dec-to-count A Aprop (inl a) = is-contr-to-count (a , λ x → proj₁ (Aprop x a))
prop-dec-to-count A Aprop (inr na) = 0ℕ , inv-≃ (empty-to-𝟘-equiv na)

prop-count-to-dec : (A : Set ℓ) → is-prop A → count A → is-decidable A
prop-count-to-dec A Aprop (0ℕ , e) =
  inr (proj₁ (count-zero-iff-empty (0ℕ , e)) refl)
prop-count-to-dec A Aprop (succℕ k , e) = inl ((proj₁ e) (inr *))

-- Remark 16.1.6
count-to-dec-eq : {A : Set ℓ} → count A → has-decidable-eq A
count-to-dec-eq (0ℕ , e) x y =
  inr λ p → (proj₁ (count-zero-iff-empty (0ℕ , e)) refl) x
count-to-dec-eq (succℕ k , (f , ((g , fg) , (h , hf)))) x y
  with Fin-decidable-eq (succℕ k) (g x) (g y)
... | inl p = inl (concat (inv (fg x)) (concat (ap f p) (fg y)))
... | inr np = inr λ q → np (ap g q)

-- Theorem 16.1.7 (i), forward direction
count-to-⊎-count : {A : Set ℓ₁} → {B : Set ℓ₂} → count A → count B → count (A ⊎ B)
count-to-⊎-count (k , e) (l , e') =
  (k +ℕ l) ,
  concat-≃ (Fin-add-equiv-⊎ k l)
    (concat-≃ (⊎-equiv-left e) (⊎-equiv-right e'))

-- Theorem 16.1.7 (ii), forward direction
-- (helper: reindexing a Σ-type along an equivalence of the base)
Σ-equiv-base : {A : Set ℓ} {A' : Set ℓ₁} → (B : A' → Set ℓ₂) → (e : A ≃ A')
  → Σ A (λ x → B (proj₁ e x)) ≃ Σ A' B
Σ-equiv-base B e =
  base-change (proj₁ e) B , f-equiv-to-base-change-equiv (proj₁ e) B (proj₂ e)

Σ-Fin-count : (k : ℕ) → (C : Fin k → Set ℓ) → ((i : Fin k) → count (C i))
  → count (Σ (Fin k) C)
Σ-Fin-count 0ℕ C cC = 0ℕ , inv-≃ (empty-to-𝟘-equiv λ x → proj₁ x)
Σ-Fin-count (succℕ k) C cC =
  count-equiv (inv-≃ (Σ-⊎-distrib C))
    (count-to-⊎-count
      (Σ-Fin-count k (λ a → C (inl a)) (λ i → cC (inl i)))
      (count-equiv (inv-≃ (Σ-𝟙 (λ b → C (inr b)))) (cC (inr *))))

count-to-Σ-count : {A : Set ℓ} → (B : A → Set ℓ₁) → count A
  → ((x : A) → count (B x)) → count (Σ A B)
count-to-Σ-count B (0ℕ , e) cB =
  0ℕ , inv-≃ (empty-to-𝟘-equiv λ {(a , b) → proj₁ (proj₁ (proj₂ e)) a})
count-to-Σ-count B (succℕ k , e) cB =
  count-equiv (Σ-equiv-base B e)
    (Σ-Fin-count (succℕ k) (λ x → B (proj₁ e x)) λ i → cB (proj₁ e i))

-- Theorem 16.1.7 (i), reverse direction
⊎-count-to-count : {A : Set ℓ₁} → {B : Set ℓ₂} → count (A ⊎ B)
  → count A × count B
⊎-count-to-count {A = A} {B = B} (k , e) =
  count-equiv P-equiv-A (count-to-Σ-count P (k , e) count-P) ,
  count-equiv Q-equiv-B (count-to-Σ-count Q (k , e) count-Q)
  where
    P : A ⊎ B → Set _
    P (inl _) = 𝟙
    P (inr _) = 𝟘

    count-P : (z : A ⊎ B) → count (P z)
    count-P (inl a) = is-contr-to-count (* , λ {* → refl})
    count-P (inr b) = 0ℕ , inv-≃ (empty-to-𝟘-equiv λ ())

    P-equiv-A : Σ (A ⊎ B) P ≃ A
    P-equiv-A =
      concat-≃ (Σ-⊎-distrib P)
        (concat-≃ (⊎-equiv-left (Σ-A-𝟙 A))
          (concat-≃ (⊎-equiv-right (Σ-A-𝟘 B)) (⊎-𝟘 A)))

    Q : A ⊎ B → Set _
    Q (inl _) = 𝟘
    Q (inr _) = 𝟙

    count-Q : (z : A ⊎ B) → count (Q z)
    count-Q (inl a) = 0ℕ , inv-≃ (empty-to-𝟘-equiv λ ())
    count-Q (inr b) = is-contr-to-count (* , λ {* → refl})

    Q-equiv-B : Σ (A ⊎ B) Q ≃ B
    Q-equiv-B =
      concat-≃ (Σ-⊎-distrib Q)
        (concat-≃ (⊎-equiv-right (Σ-A-𝟙 B))
          (concat-≃ (⊎-equiv-left (Σ-A-𝟘 A)) (𝟘-⊎ B)))

-- Theorem 16.1.7 (ii), converse direction
Σ-count-to-fib-count : {A : Set ℓ} → (B : A → Set ℓ₁) → count A
  → count (Σ A B) → (x : A) → count (B x)
Σ-count-to-fib-count {A = A} B (k , eA) (l , eAB) a =
  count-equiv (inv-≃ (proj₁ (fib-repl i)))
    (count-to-Σ-count (fib i) (l , eAB) count-fib)
  where
    i : B a → Σ A B
    i b = a , b

    fib-i-equiv : (w : Σ A B) → fib i w ≃ (a ≡ proj₁ w)
    fib-i-equiv (x , b) =
      concat-≃
        (tot-≃ λ b' → (pair-eq (i b') (x , b)) , pair-eq-is-equiv (i b') (x , b))
        (Σ-swap-drop-contr (λ z α₁ → tr B α₁ (proj₂ (i z)) ≡ b)
          λ q → equiv-to-contr-map (λ z → tr B q (proj₂ (i z))) (is-equiv-tr q) b)

    count-a≡ : (x : A) → count (a ≡ x)
    count-a≡ x =
      prop-dec-to-count (a ≡ x)
        (Hedberg (count-to-dec-eq (k , eA)) a x)
        (count-to-dec-eq (k , eA) a x)

    count-fib : (w : Σ A B) → count (fib i w)
    count-fib w = count-equiv (inv-≃ (fib-i-equiv w)) (count-a≡ (proj₁ w))

-- Theorem 16.1.7 (ii), section claim
Σ-section-count-to-count : {A : Set ℓ} → (B : A → Set ℓ₁) → ((x : A) → B x)
  → ((x : A) → count (B x)) → count (Σ A B) → count A
Σ-section-count-to-count {A = A} B b cB cΣ =
  count-equiv (inv-≃ (proj₁ (fib-repl g)))
    (count-to-Σ-count (fib g) cΣ count-fib)
  where
    g : A → Σ A B
    g a = a , b a

    fib-g-equiv : (w : Σ A B) → fib g w ≃ (b (proj₁ w) ≡ proj₂ w)
    fib-g-equiv (x , y) =
      concat-≃
        (tot-≃ λ a → (pair-eq (g a) (x , y)) , pair-eq-is-equiv (g a) (x , y))
        (concat-≃
          (inv-≃ (Σ-assoc (λ z → z ≡ x)
                          λ w → tr B (proj₂ w) (b (proj₁ w)) ≡ y))
          (inv-≃ (_ , is-equiv-pair-contr-base (identity-contr x)
                        (λ w → tr B (proj₂ w) (b (proj₁ w)) ≡ y))))

    count-b≡ : (w : Σ A B) → count (b (proj₁ w) ≡ proj₂ w)
    count-b≡ w =
      prop-dec-to-count (b (proj₁ w) ≡ proj₂ w)
        (Hedberg (count-to-dec-eq (cB (proj₁ w))) (b (proj₁ w)) (proj₂ w))
        (count-to-dec-eq (cB (proj₁ w)) (b (proj₁ w)) (proj₂ w))

    count-fib : (w : Σ A B) → count (fib g w)
    count-fib w = count-equiv (inv-≃ (fib-g-equiv w)) (count-b≡ w)

-- Theorem 16.1.7, counting subtypes
subtype-count-to-decidable : {A : Set ℓ} → (P : A → Set ℓ₁)
  → ((x : A) → is-prop (P x)) → count A → count (Σ A P)
  → (x : A) → is-decidable (P x)
subtype-count-to-decidable P Pprop (k , eA) (l , eAP) a =
  prop-count-to-dec (P a) (Pprop a)
    (Σ-count-to-fib-count P (k , eA) (l , eAP) a)

subtype-decidable-to-count : {A : Set ℓ} → (P : A → Set ℓ₁)
  → ((x : A) → is-prop (P x)) → count A → ((x : A) → is-decidable (P x))
  → count (Σ A P)
subtype-decidable-to-count P Pprop cA d =
  count-to-Σ-count P cA λ a → prop-dec-to-count (P a) (Pprop a) (d a)

subtype-count-iff-decidable : {A : Set ℓ} → (P : A → Set ℓ₁)
  → ((x : A) → is-prop (P x)) → count A
  → count (Σ A P) ↔ ((x : A) → is-decidable (P x))
subtype-count-iff-decidable P Pprop cA =
  subtype-count-to-decidable P Pprop cA , subtype-decidable-to-count P Pprop cA

-- Corollary 16.1.8
count-to-×-count : {A : Set ℓ} {B : Set ℓ₁} → count A → count B → count (A × B)
count-to-×-count {B = B} cA cB = count-to-Σ-count (λ _ → B) cA (λ _ → cB)

-- The book's proof of (ii) does not supply the decidability and propositionality
-- of the subtype below; both are obtained from the counting of A × B at the
-- point (x , y) in hand.
×-count-to-count-left : {A : Set ℓ} {B : Set ℓ₁} → count (A × B) → B → count A
×-count-to-count-left {A = A} {B = B} c b =
  count-equiv P-equiv-A (subtype-decidable-to-count P P-prop c P-dec)
  where
    P : A × B → Set _
    P w = proj₂ w ≡ b

    dec-eq-B : A → has-decidable-eq B
    dec-eq-B x y y' =
      proj₁ (iff-to-iff-decidable
              ((λ p → ap proj₂ p) , (λ p → ap (λ z → x , z) p)))
            (count-to-dec-eq c (x , y) (x , y'))

    P-dec : (w : A × B) → is-decidable (P w)
    P-dec (x , y) = dec-eq-B x y b

    P-prop : (w : A × B) → is-prop (P w)
    P-prop (x , y) = Hedberg (dec-eq-B x) y b

    P-equiv-A : Σ (A × B) P ≃ A
    P-equiv-A =
      concat-≃ (Σ-assoc (λ _ → B) (λ w → proj₂ w ≡ b))
        (proj₁ , fib-contr-to-proj₁-equiv (λ x → identity-contr b))

×-count-to-count-right : {A : Set ℓ} {B : Set ℓ₁} → count (A × B) → A → count B
×-count-to-count-right {A = A} {B = B} c a =
  count-equiv Q-equiv-B (subtype-decidable-to-count Q Q-prop c Q-dec)
  where
    Q : A × B → Set _
    Q w = proj₁ w ≡ a

    dec-eq-A : B → has-decidable-eq A
    dec-eq-A y x x' =
      proj₁ (iff-to-iff-decidable
              ((λ p → ap proj₁ p) , (λ p → ap (λ z → z , y) p)))
            (count-to-dec-eq c (x , y) (x' , y))

    Q-dec : (w : A × B) → is-decidable (Q w)
    Q-dec (x , y) = dec-eq-A y x a

    Q-prop : (w : A × B) → is-prop (Q w)
    Q-prop (x , y) = Hedberg (dec-eq-A y) x a

    Q-equiv-B : Σ (A × B) Q ≃ B
    Q-equiv-B =
      concat-≃ (Σ-assoc (λ _ → B) (λ w → proj₁ w ≡ a))
        (concat-≃ (Σ-swap (λ x y → x ≡ a))
          (proj₁ , fib-contr-to-proj₁-equiv (λ y → identity-contr a)))


-- 16.2 Double counting in type theory
-- Proposition 16.2.1
-- (i)
star-value : {X : Set ℓ} {Y : Set ℓ₁} → (e : (X ⊎ 𝟙) → (Y ⊎ 𝟙)) → is-equiv e
  → (x : X) → e (inl x) ≡ inr * → Σ Y (λ y → inl y ≡ e (inr *))
star-value {X = X} {Y = Y} e eequiv x p = star-cases (e (inr *)) refl
  where
    star-cases : (z : Y ⊎ 𝟙) → e (inr *) ≡ z → Σ Y (λ y → inl y ≡ e (inr *))
    star-cases (inl y) q = y , inv q
    star-cases (inr *) q =
      ex-falso (inl-ne-inr x *
        (is-equiv-to-injective e eequiv (concat p (inv q))))

-- (ii)
map-⊎-𝟙-aux : {X : Set ℓ} {Y : Set ℓ₁} → (e : (X ⊎ 𝟙) → (Y ⊎ 𝟙)) → is-equiv e
  → (x : X) → (u : Y ⊎ 𝟙) → e (inl x) ≡ u → Y
map-⊎-𝟙-aux e eequiv x (inl y) p = y
map-⊎-𝟙-aux e eequiv x (inr *) p = proj₁ (star-value e eequiv x p)

map-⊎-𝟙 : {X : Set ℓ} {Y : Set ℓ₁} → (e : (X ⊎ 𝟙) → (Y ⊎ 𝟙)) → is-equiv e → X → Y
map-⊎-𝟙 e eequiv x = map-⊎-𝟙-aux e eequiv x (e (inl x)) refl

map-⊎-𝟙-aux-inl : {X : Set ℓ} {Y : Set ℓ₁} → (e : (X ⊎ 𝟙) → (Y ⊎ 𝟙))
  → (eequiv : is-equiv e) → (x : X) → (u : Y ⊎ 𝟙) → (q : e (inl x) ≡ u) → (y : Y)
  → u ≡ inl y
  → map-⊎-𝟙-aux e eequiv x u q ≡ y
map-⊎-𝟙-aux-inl e eequiv x (inl y) q .y refl = refl

map-⊎-𝟙-aux-inr : {X : Set ℓ} {Y : Set ℓ₁} → (e : (X ⊎ 𝟙) → (Y ⊎ 𝟙))
  → (eequiv : is-equiv e) → (x : X) → (u : Y ⊎ 𝟙) → (q : e (inl x) ≡ u) → (r : u ≡ inr *)
  → map-⊎-𝟙-aux e eequiv x u q ≡ proj₁ (star-value e eequiv x (concat q r))
map-⊎-𝟙-aux-inr e eequiv x (inr *) q refl =
  ap (λ s → proj₁ (star-value e eequiv x s)) (inv (right-unit _))

map-⊎-𝟙-inl : {X : Set ℓ} {Y : Set ℓ₁} → (e : (X ⊎ 𝟙) → (Y ⊎ 𝟙))
  → (eequiv : is-equiv e) → (x : X) → (y : Y) → e (inl x) ≡ inl y → map-⊎-𝟙 e eequiv x ≡ y
map-⊎-𝟙-inl e eequiv x y p = map-⊎-𝟙-aux-inl e eequiv x (e (inl x)) refl y p

map-⊎-𝟙-inr : {X : Set ℓ} {Y : Set ℓ₁} → (e : (X ⊎ 𝟙) → (Y ⊎ 𝟙))
  → (eequiv : is-equiv e) → (x : X) → (p : e (inl x) ≡ inr *)
  → map-⊎-𝟙 e eequiv x ≡ proj₁ (star-value e eequiv x p)
map-⊎-𝟙-inr e eequiv x p =
  concat (map-⊎-𝟙-aux-inr e eequiv x (e (inl x)) refl p)
    (ap (λ s → proj₁ (star-value e eequiv x s)) (left-unit _))

-- (iii) g := map-⊎-𝟙 applied to the inverse equivalence; δ and ε are the instances
-- map-⊎-𝟙-inl and map-⊎-𝟙-inr at inv-≃ e.

-- (iv)
section-⊎-𝟙 : {X : Set ℓ} {Y : Set ℓ₁} → (e : (X ⊎ 𝟙) ≃ (Y ⊎ 𝟙)) → (y : Y)
  → map-⊎-𝟙 (proj₁ e) (proj₂ e) (map-⊎-𝟙 (proj₁ (inv-≃ e)) (proj₂ (inv-≃ e)) y) ≡ y
section-⊎-𝟙 {X = X} {Y = Y} e@(f , ((g , fg) , (h , hf))) y = section-cases (g (inl y)) refl
  where
    ef = proj₂ e
    eg = proj₂ (inv-≃ e)

    section-cases : (z : X ⊎ 𝟙) → g (inl y) ≡ z
      → map-⊎-𝟙 f ef (map-⊎-𝟙 g eg y) ≡ y
    section-cases (inl x) p =
      map-⊎-𝟙-inl f ef (map-⊎-𝟙 g eg y) y
        (concat (ap (λ t → f (inl t)) (map-⊎-𝟙-inl g eg y x p))
                (concat (ap f (inv p)) (fg (inl y))))
    section-cases (inr *) p =
      ap (λ { (inl a) → a ; (inr _) → y })
         (concat (ap inl (map-⊎-𝟙-inr f ef (map-⊎-𝟙 g eg y) q))
                 (concat (proj₂ (star-value f ef (map-⊎-𝟙 g eg y) q))
                         (concat (ap f (inv p)) (fg (inl y)))))
      where
        q : f (inl (map-⊎-𝟙 g eg y)) ≡ inr *
        q = concat (ap (λ t → f (inl t)) (map-⊎-𝟙-inr g eg y p))
              (concat (ap f (proj₂ (star-value g eg y p))) (fg (inr *)))

retraction-⊎-𝟙 : {X : Set ℓ} {Y : Set ℓ₁} → (e : (X ⊎ 𝟙) ≃ (Y ⊎ 𝟙)) → (x : X)
  → map-⊎-𝟙 (proj₁ (inv-≃ e)) (proj₂ (inv-≃ e)) (map-⊎-𝟙 (proj₁ e) (proj₂ e) x) ≡ x
retraction-⊎-𝟙 {X = X} {Y = Y} e@(f , ((g , fg) , (h , hf))) x = retraction-cases (f (inl x)) refl
  where
    ef = proj₂ e
    eg = proj₂ (inv-≃ e)

    -- g (f u) ≡ u
    gf : (u : X ⊎ 𝟙) → g (f u) ≡ u
    gf = proj₂ (proj₂ (equiv-to-inverse f ef))

    retraction-cases : (z : Y ⊎ 𝟙) → f (inl x) ≡ z
      → map-⊎-𝟙 g eg (map-⊎-𝟙 f ef x) ≡ x
    retraction-cases (inl y) p =
      concat (ap (map-⊎-𝟙 g eg) (map-⊎-𝟙-inl f ef x y p))
        (map-⊎-𝟙-inl g eg y x (concat (ap g (inv p)) (gf (inl x))))
    retraction-cases (inr *) p =
      ap (λ { (inl a) → a ; (inr _) → x })
         (concat (ap inl (map-⊎-𝟙-inr g eg (map-⊎-𝟙 f ef x) q))
                 (concat (proj₂ (star-value g eg (map-⊎-𝟙 f ef x) q))
                         (concat (ap g (inv p)) (gf (inl x)))))
      where
        q : g (inl (map-⊎-𝟙 f ef x)) ≡ inr *
        q = concat (ap (λ t → g (inl t)) (map-⊎-𝟙-inr f ef x p))
              (concat (ap g (proj₂ (star-value f ef x p))) (gf (inr *)))

⊎-𝟙-equiv-to-equiv : {X : Set ℓ} {Y : Set ℓ₁} → (X ⊎ 𝟙) ≃ (Y ⊎ 𝟙) → X ≃ Y
⊎-𝟙-equiv-to-equiv {X = X} {Y = Y} e =
  map-⊎-𝟙 (proj₁ e) (proj₂ e) ,
  ((map-⊎-𝟙 (proj₁ (inv-≃ e)) (proj₂ (inv-≃ e)) , section-⊎-𝟙 e) ,
   (map-⊎-𝟙 (proj₁ (inv-≃ e)) (proj₂ (inv-≃ e)) , retraction-⊎-𝟙 e))

-- Theorem 16.2.2
Fin-equiv-to-same-ℕ : (k l : ℕ) → Fin k ≃ Fin l → k ≡ l
Fin-equiv-to-same-ℕ 0ℕ 0ℕ (e , eequiv) = refl
Fin-equiv-to-same-ℕ 0ℕ (succℕ l) (e , eequiv) =
  ex-falso ((proj₁ (proj₂ eequiv)) (inr *))
Fin-equiv-to-same-ℕ (succℕ k) 0ℕ (e , eequiv) = ex-falso (e (inr *))
Fin-equiv-to-same-ℕ (succℕ k) (succℕ l) (e , eequiv) =
  ap succℕ (Fin-equiv-to-same-ℕ k l (⊎-𝟙-equiv-to-equiv (e , eequiv)))

-- 16.3 Finite types

-- Definition 16.3.1
is-finite : (X : Set ℓ) → Set _
is-finite X = ∥ count X ∥

𝔽 : Set _
𝔽 = Σ Set is-finite

BS : (k : ℕ) → Set _
BS k = Σ Set (λ X → ∥ Fin k ≃ X ∥)

-- Remark 16.3.2
count-to-finite : (X : Set ℓ) → count X → is-finite X
count-to-finite X cX = η cX

equiv-finite-to-finite : {X : Set ℓ} {Y : Set ℓ₁} → X ≃ Y → is-finite Y → is-finite X
equiv-finite-to-finite e Yfin = map-prop-trunc (count-equiv (inv-≃ e)) Yfin

is-decidable-is-prop : {A : Set ℓ} → is-prop A → is-prop (is-decidable A)
is-decidable-is-prop {A = A} Aprop = to-neg-to-prop-⊎ Aprop (¬-prop A) λ z z₁ → z₁ z

finite-to-set : {X : Set ℓ} → is-finite X → is-set X
finite-to-set {X = X} Xfin =
  rec-prop-trunc (is-set X)
    (Π-prop _ (λ x → Π-prop _ λ y → trunc-is-prop (x ≡ y)))
    (λ c → Hedberg (count-to-dec-eq c)) Xfin

finite-to-dec-eq : {X : Set ℓ} → is-finite X → has-decidable-eq X
finite-to-dec-eq {X = X} Xfin =
  rec-prop-trunc (has-decidable-eq X)
    (Π-prop _ (λ x → Π-prop _ λ y →
      is-decidable-is-prop (finite-to-set Xfin x y)))
    count-to-dec-eq Xfin

-- Theorem 16.3.3
-- (helper: the number k is determined by a merely-existing equivalence)
trunc-Fin-equiv-to-same-ℕ : {X : Set ℓ} → (k l : ℕ)
  → ∥ Fin k ≃ X ∥ → ∥ Fin l ≃ X ∥ → k ≡ l
trunc-Fin-equiv-to-same-ℕ k l u v =
  rec-prop-trunc (k ≡ l) (ℕ-set k l)
    (λ e → rec-prop-trunc (k ≡ l) (ℕ-set k l)
      (λ e' → Fin-equiv-to-same-ℕ k l (concat-≃ e (inv-≃ e'))) v) u

is-finite' : (X : Set ℓ) → Set _
is-finite' X = Σ ℕ (λ k → ∥ Fin k ≃ X ∥)

is-finite'-is-prop : (X : Set ℓ) → is-prop (is-finite' X)
is-finite'-is-prop X = is-prop'-to-is-prop λ { (k , u) (l , v) →
  let p = trunc-Fin-equiv-to-same-ℕ k l u v
  in eq-pair _ _ (p , is-prop-to-is-prop' (prop-trunc-is-prop _)
       (tr (λ k₁ → ∥ Fin k₁ ≃ X ∥) p u) v) }

is-finite-to-is-finite' : (X : Set ℓ) → is-finite X → is-finite' X
is-finite-to-is-finite' X Xfin =
  rec-prop-trunc (is-finite' X) (is-finite'-is-prop X)
    (λ { (k , e) → k , η e }) Xfin

is-finite'-to-is-finite : (X : Set ℓ) → is-finite' X → is-finite X
is-finite'-to-is-finite X (k , u) =
  rec-prop-trunc (is-finite X) (prop-trunc-is-prop _) (λ e → η (k , e)) u

card : (X : Set ℓ) → is-finite' X → ℕ
card X Xfin' = proj₁ Xfin'

𝔽-equiv-Σ-BS : 𝔽 ≃ Σ ℕ BS
𝔽-equiv-Σ-BS =
  concat-≃
    (tot (is-finite-to-is-finite') ,
      fam-equiv-to-tot-equiv is-finite-to-is-finite' λ X →
        proj₂ (iff-to-≃ (prop-trunc-is-prop _) (is-finite'-is-prop X)
          (is-finite-to-is-finite' X , is-finite'-to-is-finite X)))
    (Σ-swap λ X k → ∥ Fin k ≃ X ∥)

-- Proposition 16.3.5
-- (helper: finite choice for Fin k, by induction on k)
finite-choice-Fin : (k : ℕ) → (B : Fin k → Set ℓ)
  → ((i : Fin k) → ∥ B i ∥) → ∥ ((i : Fin k) → B i) ∥
finite-choice-Fin 0ℕ B h =
  rec-prop-trunc ∥ ((i : Fin 0ℕ) → B i) ∥ (prop-trunc-is-prop _)
    (λ z → z) (η (η λ ()))
finite-choice-Fin (succℕ k) B h = map-prop-trunc (λ {x (inl n) → proj₁ x n
                                                   ; x (inr *) → proj₂ x}) both
  where
    IH : ∥ ((i : Fin k) → B (inl i)) ∥
    IH = finite-choice-Fin k (λ i → B (inl i)) (λ i → h (inl i))

    both : ∥ ((i : Fin k) → B (inl i)) × B (inr *) ∥
    both = proj₁ (inv-≃ prop-trunc-×-≃-×-prop-trunc) (IH , h (inr *))

finite-choice : {A : Set ℓ} {B : A → Set ℓ₁} → is-finite A
  → ((x : A) → ∥ B x ∥) → ∥ ((x : A) → B x) ∥
finite-choice {A = A} {B = B} Afin h =
  rec-prop-trunc ∥ ((x : A) → B x) ∥ (prop-trunc-is-prop _) from-counting Afin
  where
    from-counting : count A → ∥ ((x : A) → B x) ∥
    from-counting (k , e) =
      map-prop-trunc (map-Π-≃ e (B ∘ proj₁ e) B λ i z → z)
        (finite-choice-Fin k (B ∘ proj₁ e) λ i → h (proj₁ e i))

-- Theorem 16.3.6 (i)
finite-to-⊎-finite : {X : Set ℓ} {Y : Set ℓ₁} → is-finite X → is-finite Y
  → is-finite (X ⊎ Y)
finite-to-⊎-finite {X = X} {Y = Y} Xfin Yfin =
  rec-prop-trunc (is-finite (X ⊎ Y)) (prop-trunc-is-prop _)
    (λ cX → rec-prop-trunc (is-finite (X ⊎ Y)) (prop-trunc-is-prop _)
      (λ cY → η (count-to-⊎-count cX cY)) Yfin) Xfin

⊎-finite-to-finite : {X : Set ℓ} {Y : Set ℓ₁} → is-finite (X ⊎ Y)
  → is-finite X × is-finite Y
⊎-finite-to-finite {X = X} {Y = Y} XYfin =
  rec-prop-trunc (is-finite X) (prop-trunc-is-prop _)
    (λ cXY → η (proj₁ (⊎-count-to-count cXY))) XYfin ,
  rec-prop-trunc (is-finite Y) (prop-trunc-is-prop _)
    (λ cXY → η (proj₂ (⊎-count-to-count cXY))) XYfin

-- Theorem 16.3.6 (ii)
finite-to-×-finite : {X : Set ℓ} {Y : Set ℓ₁} → is-finite X → is-finite Y
  → is-finite (X × Y)
finite-to-×-finite {X = X} {Y = Y} Xfin Yfin =
  rec-prop-trunc (is-finite (X × Y)) (prop-trunc-is-prop _)
    (λ cX → rec-prop-trunc (is-finite (X × Y)) (prop-trunc-is-prop _)
      (λ cY → η (count-to-Σ-count (λ _ → Y) cX λ _ → cY)) Yfin) Xfin

×-finite-to-finite-left : {X : Set ℓ} {Y : Set ℓ₁} → is-finite (X × Y) → Y
  → is-finite X
×-finite-to-finite-left {X = X} {Y = Y} XYfin y =
  rec-prop-trunc (is-finite X) (prop-trunc-is-prop _)
    (λ cXY → η (×-count-to-count-left cXY y)) XYfin

×-finite-to-finite-right : {X : Set ℓ} {Y : Set ℓ₁} → is-finite (X × Y) → X
  → is-finite Y
×-finite-to-finite-right {X = X} {Y = Y} XYfin x =
  rec-prop-trunc (is-finite Y) (prop-trunc-is-prop _)
    (λ cXY → η (×-count-to-count-right cXY x)) XYfin

-- Theorem 16.3.6 (iii)
-- (helpers: a counted type is decidable, hence finite types are
-- merely-inhabited-or-empty and their negations are finite)
count-to-dec : {X : Set ℓ} → count X → is-decidable X
count-to-dec {ℓ} {X} (0ℕ , e) = inr (proj₁ (inv-≃ e))
count-to-dec {ℓ} {X} (succℕ k , e) = inl (proj₁ e (inr *))

-- decidability of a type upgrades to decidability of its truncation
dec-trunc : {X : Set ℓ} → is-decidable X → is-decidable ∥ X ∥
dec-trunc (inl x) = inl (η x)
dec-trunc (inr n) = inr λ tx → (rec-prop-trunc Empty (λ ()) n tx)

finite-to-dec-trunc : {X : Set ℓ} → is-finite X → is-decidable ∥ X ∥
finite-to-dec-trunc {X = X} Xfin =
  rec-prop-trunc (is-decidable ∥ X ∥)
    (is-decidable-is-prop (prop-trunc-is-prop _))
    (λ cX → dec-trunc (count-to-dec cX)) Xfin

finite-to-¬-finite : {X : Set ℓ} → is-finite X → is-finite (¬ X)
finite-to-¬-finite {X = X} Xfin =
  rec-prop-trunc (is-finite (¬ X)) (prop-trunc-is-prop _)
    (λ cX → η (prop-dec-to-count (¬ X) (¬-prop X) (¬-is-decidable (count-to-dec cX)))) Xfin

-- (helper: the fibre of the section map x ↦ (x , f x) at (x , y) is f x ≡ y)
fib-section-≃-≡ : {A : Set ℓ} → (B : A → Set ℓ₁) → (f : (x : A) → B x)
  → (z : Σ A B) → fib (λ x → x , f x) z ≃ (f (proj₁ z) ≡ proj₂ z)
fib-section-≃-≡ {A = A} B f (a , y) =
  concat-≃
    (tot (λ x → pair-eq (x , f x) (a , y)) ,
     fam-equiv-to-tot-equiv (λ x → pair-eq (x , f x) (a , y)) λ x → pair-eq-is-equiv (x , f x) (a , y))
    (concat-≃
      (inv-≃ (Σ-assoc (λ z → z ≡ a) λ x → tr B (proj₂ x) (f (proj₁ x)) ≡ y))
      (inv-≃ (_,_ (proj₁ (identity-contr a)) ,
              is-equiv-pair-contr-base (identity-contr a) λ x → tr B (proj₂ x) (f (proj₁ x)) ≡ y)))

finite-fam-to-Σ-finite : {A : Set ℓ} → (B : A → Set ℓ₁) → is-finite A
  → ((x : A) → is-finite (B x)) → is-finite (Σ A B)
finite-fam-to-Σ-finite {A = A} B Afin Bfin =
  rec-prop-trunc (is-finite (Σ A B)) (prop-trunc-is-prop _)
    (λ cA → rec-prop-trunc (is-finite (Σ A B)) (prop-trunc-is-prop _)
      (λ cB → η (count-to-Σ-count B cA cB)) (finite-choice Afin λ x → Bfin x)) Afin

Σ-finite-to-finite-fam : {A : Set ℓ} → (B : A → Set ℓ₁) → is-finite A
  → is-finite (Σ A B) → (x : A) → is-finite (B x)
Σ-finite-to-finite-fam {A = A} B Afin ΣABfin x =
  rec-prop-trunc (is-finite (B x)) (prop-trunc-is-prop _)
    (λ cA → rec-prop-trunc (is-finite (B x)) (prop-trunc-is-prop _)
      (λ cAB → η (Σ-count-to-fib-count B cA cAB x)) ΣABfin) Afin

finite-to-set-Σ-¬-finite : {A : Set ℓ} → (B : A → Set ℓ₁)
  → ((x : A) → is-finite (B x)) → is-finite (Σ A B) → is-finite A
  → is-set A × is-finite (Σ A (λ x → ¬ (B x)))
finite-to-set-Σ-¬-finite {A = A} B Bfin ΣABfin Afin = Aset , ¬B-fin
  where
    Aset : is-set A
    Aset = finite-to-set Afin

    ¬B-fin : is-finite (Σ A (λ x → ¬ (B x)))
    ¬B-fin = finite-fam-to-Σ-finite (λ x → ¬ (B x)) Afin λ x → finite-to-¬-finite (Bfin x)

sec-finite-to-finite : {A : Set ℓ} → (B : A → Set ℓ₁)
  → ((x : A) → is-finite (B x)) → is-finite (Σ A B) → ((x : A) → B x)
  → is-finite A
sec-finite-to-finite {A = A} B Bfin ΣABfin f =
  rec-prop-trunc (is-finite A) (prop-trunc-is-prop _) from-counting ΣABfin
  where
    s : A → Σ A B
    s x = x , f x

    P : Σ A B → Set _
    P z = fib s z

    B-set : (z : Σ A B) → is-set (B (proj₁ z))
    B-set z = finite-to-set (Bfin (proj₁ z))

    ≡-prop : (z : Σ A B) → is-prop (f (proj₁ z) ≡ proj₂ z)
    ≡-prop z = B-set z (f (proj₁ z)) (proj₂ z)

    P-prop : (z : Σ A B) → is-prop (P z)
    P-prop z = (proj₂ (≃-to-iff-prop (fib-section-≃-≡ B f z))) (≡-prop z)

    P-dec : (z : Σ A B) → is-decidable (P z)
    P-dec z =
      proj₁ (iff-to-iff-decidable (≃-to-iff (≡-prop z) (P-prop z) (inv-≃ (fib-section-≃-≡ B f z)))) ≡-dec
      where
        ≡-dec : is-decidable (f (proj₁ z) ≡ proj₂ z)
        ≡-dec = rec-prop-trunc (is-decidable (f (proj₁ z) ≡ proj₂ z)) (is-decidable-is-prop (≡-prop z))
          (λ cBz → count-to-dec-eq cBz (f (proj₁ z)) (proj₂ z)) (Bfin (proj₁ z))

    A-equiv : A ≃ Σ (Σ A B) P
    A-equiv = proj₁ (fib-repl s)

    from-counting : count (Σ A B) → is-finite A
    from-counting c =
      η (count-equiv (inv-≃ A-equiv)
          (count-to-Σ-count P c λ z → prop-dec-to-count (P z) (P-prop z) (P-dec z)))

-- (helper: restricting B to the base points where it is merely inhabited
--  does not change the total space)
Σ-Σ-trunc-≃ : {A : Set ℓ} → (B : A → Set ℓ₁)
  → Σ (Σ A (λ x → ∥ B x ∥)) (λ t → B (proj₁ t)) ≃ Σ A B
Σ-Σ-trunc-≃ B =
  concat-≃ (Σ-assoc (λ x → ∥ B x ∥) λ t → B (proj₁ t))
    (tot (λ x → proj₂) ,
     fam-equiv-to-tot-equiv (λ x → proj₂) λ x →
       ((λ b → η b , b) , λ b → refl) ,
       ((λ b → η b , b) , λ { (t , b) → eq-pair× (proj₁ (prop-trunc-is-prop (B x) (η b) t)) refl }))

set-Σ-¬-finite-to-finite : {A : Set ℓ} → (B : A → Set ℓ₁)
  → ((x : A) → is-finite (B x)) → is-finite (Σ A B)
  → is-set A × is-finite (Σ A (λ x → ¬ (B x))) → is-finite A
set-Σ-¬-finite-to-finite {A = A} B Bfin ΣABfin (Aset , ΣA¬Bfin) =
  equiv-finite-to-finite A-equiv (finite-to-⊎-finite ∥B∥-fin ΣA¬Bfin)
  where
    A-equiv : A ≃ (Σ A (λ x → ∥ B x ∥) ⊎ Σ A (λ x → ¬ (B x)))
    A-equiv =
      concat-≃ (inv-≃ (Σ-A-𝟙 A))
        (concat-≃
          ((tot λ x _ → dec-B x) ,
           fam-equiv-to-tot-equiv (λ x _ → dec-B x) λ x →
             contr-contr-to-equiv (λ _ → dec-B x) (* , λ {* → refl})
               (⊕-to-contr-⊎ (⊕-B x (dec-B x)) (prop-trunc-is-prop _) (¬-prop _)))
          (Σ-distrib-⊎ (λ x → ∥ B x ∥) λ x → ¬ (B x)))
      where
        dec-B : (x : A) → ∥ B x ∥ ⊎ ¬ (B x)
        dec-B x = aux (finite-to-dec-trunc (Bfin x))
          where
            aux : is-decidable ∥ B x ∥ → ∥ B x ∥ ⊎ ¬ (B x)
            aux (inl tbx) = inl tbx
            aux (inr ntbx) = inr λ bx → ntbx (η bx)

        ⊕-B : (x : A) → ∥ B x ∥ ⊎ ¬ (B x) → ∥ B x ∥ ⊕ ¬ (B x)
        ⊕-B x (inl tbx) = inl (tbx , λ nbx → rec-prop-trunc Empty (λ ()) nbx tbx)
        ⊕-B x (inr nbx) = inr (nbx , λ tbx → rec-prop-trunc Empty (λ ()) nbx tbx)

    ∥B∥-fin : is-finite (Σ A (λ x → ∥ B x ∥))
    ∥B∥-fin =
      rec-prop-trunc (is-finite (Σ A (λ x → ∥ B x ∥))) (prop-trunc-is-prop _) from-counting ΣABfin
      where
        dec-eq : (a x : A) → ∥ B x ∥ → is-decidable (a ≡ x)
        dec-eq a x tx = rec-prop-trunc (is-decidable (a ≡ x)) (is-decidable-is-prop (Aset a x))
          (λ bx → to-dec (finite-to-dec-trunc (equiv-finite-to-finite (inv-≃ (fib-fib-incl-≃-≡ B a x bx))
            (finite-fam-to-Σ-finite (λ b → (a , b) ≡ (x , bx)) (Bfin a)
              (λ b → η (prop-dec-to-count _ (finite-to-set ΣABfin _ _) (finite-to-dec-eq ΣABfin _ _)))))))
          tx
          where
            to-dec : {a x : A} → is-decidable ∥ a ≡ x ∥ → is-decidable (a ≡ x)
            to-dec (inl t) = inl (rec-prop-trunc _ (Aset _ _) (λ p → p) t)
            to-dec (inr n) = inr (λ p → n (η p))

        section : count (Σ A B) → (t : Σ A (λ x → ∥ B x ∥)) → B (proj₁ t)
        section (k , (f , ((g , fg) , _))) (a , ta) =
          tr B (proj₂ (pick a ta)) (proj₂ (f (proj₁ (pick a ta))))
          where
            pick : (a : A) → ∥ B a ∥ → Σ (Fin k) (λ i → proj₁ (f i) ≡ a)
            pick a ta = ∃-to-Σ-decidableFin k (λ i → proj₁ (f i) ≡ a)
              (λ i → dec-eq (proj₁ (f i)) a ta)
              (rec-prop-trunc _ (prop-trunc-is-prop _) (λ b → η (g (a , b) , ap proj₁ (fg (a , b)))) ta)

        from-counting : count (Σ A B) → is-finite (Σ A (λ x → ∥ B x ∥))
        from-counting e =
          sec-finite-to-finite (λ t → B (proj₁ t)) (λ t → Bfin (proj₁ t))
            (equiv-finite-to-finite (Σ-Σ-trunc-≃ B) ΣABfin) (section e)


-- Exercises
-- 16.1
-- (a)
Fin-pow-equiv-→ : (n m : ℕ) → Fin (n ^ℕ m) ≃ (Fin m → Fin n)
Fin-pow-equiv-→ n 0ℕ = (λ z ()) , contr-contr-to-equiv (λ z ()) ((inr *) , λ {(inl ()) ; (inr *) → refl}) ((λ ()) , λ {x → eq-htpy _ _ λ ()})
Fin-pow-equiv-→ n (succℕ m) = concat-≃ (Fin-mul-equiv-× n (n ^ℕ m)) (concat-≃ (×-equiv-right (Fin-pow-equiv-→ n m)) (concat-≃ (×-symm (Fin n) (Fin m → Fin n)) (concat-≃ (×-equiv-right (inv-≃ (Π-𝟙 λ * →  Fin n))) (inv-≃ (ev-⊎ (Fin m) 𝟙 (Fin n) , ⊎-up (Fin m) 𝟙 (Fin n))))))

finite-to-→-finite : {A : Set ℓ} {B : Set ℓ₁} → is-finite A → is-finite B → is-finite (A → B)
finite-to-→-finite {A = A} {B = B} Afin Bfin =
  rec-prop-trunc (is-finite (A → B)) (prop-trunc-is-prop _)
    (λ {(n , e) → rec-prop-trunc (is-finite (A → B)) (prop-trunc-is-prop _)
      (λ {(m , e') → η ((m ^ℕ n) ,
        concat-≃ (Fin-pow-equiv-→ m n)
          (concat-≃ (precomp (proj₁ (inv-≃ e)) (Fin m) , precomp-equiv-to-equiv (inv-≃ e) (Fin m))
            (map-Π (λ _ → Fin m) (λ _ → B) (λ _ → proj₁ e') ,
             fam-equiv-to-Π-equiv (λ _ → Fin m) (λ _ → B) (λ _ → proj₁ e') (λ _ → proj₂ e'))))})
      Bfin})
    Afin

-- (b)
-- (helpers for (b): generic facts about equivalences)
-- transport in a constant family is trivial
tr-triv : {A : Set ℓ} {C : Set ℓ₁} {u v : A} (q : u ≡ v) {c c' : C}
  → c ≡ c' → tr (λ _ → C) q c ≡ c'
tr-triv refl eq = eq

-- two equivalences with equal underlying maps are equal
eq-≃ : {X : Set ℓ} {Y : Set ℓ₁} → (e e' : X ≃ Y) → proj₁ e ≡ proj₁ e' → e ≡ e'
eq-≃ (f , ef) (f' , ef') q =
  eq-pair (f , ef) (f' , ef') (q , is-prop-to-is-prop' (equiv-is-prop f') (tr is-equiv q ef) ef')

-- injectivity of inl, as a constructor
inl-inj : {A : Set ℓ} {B : Set ℓ₁} {a b : A} → _≡_ {A = A ⊎ B} (inl a) (inl b) → a ≡ b
inl-inj refl = refl

-- anything other than the point is of the form inl y
not-inr-to-inl : {A : Set ℓ} (w : A ⊎ 𝟙) → ¬ (w ≡ inr *) → Σ A (λ y → w ≡ inl y)
not-inr-to-inl (inl y) nw = y , refl
not-inr-to-inl (inr *) nw = ex-falso (nw refl)

-- (helper: the underlying map of concat-≃, since it's stuck on an abstract equivalence)
concat-≃-apply : {A : Set ℓ} {B : Set ℓ₁} {C : Set ℓ₂} (e1 : A ≃ B) (e2 : B ≃ C) (x : A)
  → proj₁ (concat-≃ e1 e2) x ≡ proj₁ e2 (proj₁ e1 x)
concat-≃-apply (f , ((sf , fsf) , (rf , rff))) (g , ((sg , gsg) , (rg , rgg))) x = refl

⊎-equiv-left-inl : {A : Set ℓ} {A' : Set ℓ₁} {B : Set ℓ₂} (e : A ≃ A') (x : A)
  → proj₁ (⊎-equiv-left {B = B} e) (inl x) ≡ inl (proj₁ e x)
⊎-equiv-left-inl (f , ef) x = refl

⊎-equiv-left-inr : {A : Set ℓ} {A' : Set ℓ₁} {B : Set ℓ₂} (e : A ≃ A') (y : B)
  → proj₁ (⊎-equiv-left {B = B} e) (inr y) ≡ inr y
⊎-equiv-left-inr (f , ef) y = refl

-- conjugating by an equivalence X ≃ Y gives an equivalence of the equivalence-types
≃-conj : {X : Set ℓ} {Y : Set ℓ₁} → X ≃ Y → (X ≃ X) ≃ (Y ≃ Y)
≃-conj {X = X} {Y = Y} e@(f , fe) = Λ , ((Γ , sec-pf) , (Γ , retr-pf))
  where
    g : Y → X
    g = proj₁ (equiv-to-inverse f fe)

    fg : f ∘ g ∼ id
    fg = proj₁ (proj₂ (equiv-to-inverse f fe))

    gf : g ∘ f ∼ id
    gf = proj₂ (proj₂ (equiv-to-inverse f fe))

    Λ : X ≃ X → Y ≃ Y
    Λ φ = concat-≃ (inv-≃ e) (concat-≃ φ e)

    Γ : Y ≃ Y → X ≃ X
    Γ ψ = concat-≃ e (concat-≃ ψ (inv-≃ e))

    chain-Λ : (φ : X ≃ X) (y : Y) → proj₁ (Λ φ) y ≡ f (proj₁ φ (g y))
    chain-Λ φ y = concat (concat-≃-apply (inv-≃ e) (concat-≃ φ e) y) (concat-≃-apply φ e (g y))

    chain-Γ : (ψ : Y ≃ Y) (x : X) → proj₁ (Γ ψ) x ≡ g (proj₁ ψ (f x))
    chain-Γ ψ x = concat (concat-≃-apply e (concat-≃ ψ (inv-≃ e)) x) (concat-≃-apply ψ (inv-≃ e) (f x))

    -- a round trip through a map and an inverse (on either side) is the identity
    round-trip : {U : Set ℓ₂} {V : Set ℓ₃} (f' : U → V) (g' : V → U) → (g' ∘ f' ∼ id)
      → (φ : U ≃ U) (u : U) → g' (f' (proj₁ φ (g' (f' u)))) ≡ proj₁ φ u
    round-trip f' g' gf' φ u = concat (gf' (proj₁ φ (g' (f' u)))) (ap (proj₁ φ) (gf' u))

    sec-pf : (ψ : Y ≃ Y) → Λ (Γ ψ) ≡ ψ
    sec-pf ψ = eq-≃ (Λ (Γ ψ)) ψ (eq-htpy _ _ (λ y →
      concat (chain-Λ (Γ ψ) y) (concat (ap f (chain-Γ ψ (g y))) (round-trip g f fg ψ y))))

    retr-pf : (φ : X ≃ X) → Γ (Λ φ) ≡ φ
    retr-pf φ = eq-≃ (Γ (Λ φ)) φ (eq-htpy _ _ (λ x →
      concat (chain-Γ (Λ φ) x) (concat (ap g (chain-Λ φ (f x))) (round-trip f g gf φ x))))

-- Exercise 16.1 (b)
Fin-fact-equiv-Fin-equiv : (n : ℕ) → Fin (factorialℕ n) ≃ (Fin n ≃ Fin n)
Fin-fact-equiv-Fin-equiv 0ℕ = (λ x → empty-to-𝟘-equiv λ ()) , contr-contr-to-equiv (λ x → empty-to-𝟘-equiv λ ()) ((inr *) , λ {(inl ()); (inr *) → refl}) (is-prop'-to-inhab-contr (is-prop-to-is-prop' (≃-prop (λ ()) (λ ()))) (empty-to-𝟘-equiv λ ()))
Fin-fact-equiv-Fin-equiv (succℕ n) = concat-≃ (Fin-mul-equiv-× (succℕ n) (factorialℕ n)) (concat-≃ (×-equiv-right (Fin-fact-equiv-Fin-equiv n)) perm-equiv)
  where
    -- a permutation of n+1 points is a choice of image for the last point plus a permutation of the rest
    perm-equiv : (Fin (succℕ n) × (Fin n ≃ Fin n)) ≃ (Fin (succℕ n) ≃ Fin (succℕ n))
    perm-equiv = fwd , ((bwd , fwd-bwd) , (bwd , bwd-fwd))
      where
        -- the transposition swapping z and the last point
        swap : Fin (succℕ n) → Fin (succℕ n) → Fin (succℕ n)
        swap z x with Fin-decidable-eq (succℕ n) z x
        ... | inl p = inr *
        ... | inr np with Fin-decidable-eq (succℕ n) x (inr *)
        ... | inl q = z
        ... | inr nq = x

        -- computation facts for swap, matching its own case split
        swap-eq : (z x : Fin (succℕ n)) → z ≡ x → swap z x ≡ inr *
        swap-eq z x p with Fin-decidable-eq (succℕ n) z x
        ... | inl _ = refl
        ... | inr np = ex-falso (np p)

        swap-pt : (z x : Fin (succℕ n)) → ¬ (z ≡ x) → x ≡ inr * → swap z x ≡ z
        swap-pt z x np q with Fin-decidable-eq (succℕ n) z x
        ... | inl p = ex-falso (np p)
        ... | inr _ with Fin-decidable-eq (succℕ n) x (inr *)
        ...   | inl _ = refl
        ...   | inr nq = ex-falso (nq q)

        swap-fix : (z x : Fin (succℕ n)) → ¬ (z ≡ x) → ¬ (x ≡ inr *) → swap z x ≡ x
        swap-fix z x np nq with Fin-decidable-eq (succℕ n) z x
        ... | inl p = ex-falso (np p)
        ... | inr _ with Fin-decidable-eq (succℕ n) x (inr *)
        ...   | inl q = ex-falso (nq q)
        ...   | inr _ = refl

        -- swap-swap mirrors swap's own case split with nested `with`s,
        -- so each reduction fires the same way it does inside swap itself.
        swap-swap : (x : Fin (succℕ n)) → (swap x) ∘ (swap x) ∼ id
        swap-swap x z with Fin-decidable-eq (succℕ n) x z
        swap-swap x z | inl refl with Fin-decidable-eq (succℕ n) x x
        swap-swap x z | inl refl | inl _ with Fin-decidable-eq (succℕ n) x (inr *)
        swap-swap x z | inl refl | inl _ | inl q = inv q
        swap-swap x z | inl refl | inl _ | inr _ = refl
        swap-swap x z | inl refl | inr absurd = ex-falso (absurd refl)
        swap-swap x z | inr np with Fin-decidable-eq (succℕ n) z (inr *)
        swap-swap x z | inr np | inl q with Fin-decidable-eq (succℕ n) x x
        swap-swap x z | inr np | inl q | inl _ = inv q
        swap-swap x z | inr np | inl q | inr absurd = ex-falso (absurd refl)
        swap-swap x z | inr np | inr nq with Fin-decidable-eq (succℕ n) x z
        swap-swap x z | inr np | inr nq | inl p = ex-falso (np p)
        swap-swap x z | inr np | inr nq | inr _ with Fin-decidable-eq (succℕ n) z (inr *)
        swap-swap x z | inr np | inr nq | inr _ | inl q' = ex-falso (nq q')
        swap-swap x z | inr np | inr nq | inr _ | inr _ = refl

        transp : Fin (succℕ n) → Fin (succℕ n) ≃ Fin (succℕ n)
        transp z = swap z , ((swap z , swap-swap z) , (swap z , swap-swap z))

        fwd : (Fin (succℕ n) × (Fin n ≃ Fin n)) → (Fin (succℕ n) ≃ Fin (succℕ n))
        fwd (z , g) = concat-≃ (⊎-equiv-left g) (transp z)

        bwd : (Fin (succℕ n) ≃ Fin (succℕ n)) → (Fin (succℕ n) × (Fin n ≃ Fin n))
        bwd e = proj₁ e (inr *) , ⊎-𝟙-equiv-to-equiv e

        swap-inr-fix : (z : Fin (succℕ n)) → swap z (inr *) ≡ z
        swap-inr-fix z with Fin-decidable-eq (succℕ n) z (inr *)
        ... | inl q = inv q
        ... | inr nq = refl

        fwd-bwd : (e : Fin (succℕ n) ≃ Fin (succℕ n)) → fwd (bwd e) ≡ e
        fwd-bwd e = eq-≃ (fwd (bwd e)) e (eq-htpy _ _ f-hom)
          where
            f : Fin (succℕ n) → Fin (succℕ n)
            f = proj₁ e

            fe : is-equiv f
            fe = proj₂ e

            z : Fin (succℕ n)
            z = f (inr *)

            g : Fin n ≃ Fin n
            g = ⊎-𝟙-equiv-to-equiv e

            h' : Fin (succℕ n) → Fin (succℕ n)
            h' = proj₁ (fwd (bwd e))

            h'-inl : (i : Fin n) → h' (inl i) ≡ swap z (inl (map-⊎-𝟙 f fe i))
            h'-inl i = concat (concat-≃-apply (⊎-equiv-left g) (transp z) (inl i))
                               (ap (proj₁ (transp z)) (⊎-equiv-left-inl g i))

            h'-inr* : h' (inr *) ≡ swap z (inr *)
            h'-inr* = concat (concat-≃-apply (⊎-equiv-left g) (transp z) (inr *))
                              (ap (proj₁ (transp z)) (⊎-equiv-left-inr g *))

            p1' : h' (inr *) ≡ f (inr *)
            p1' = concat h'-inr* (swap-inr-fix z)

            -- fwd (bwd e) reconstructs e itself, pointwise
            f-hom : (x : Fin (succℕ n)) → h' x ≡ f x
            f-hom (inr *) = p1'
            f-hom (inl i) with Fin-decidable-eq (succℕ n) (f (inl i)) (inr *)
            f-hom (inl i) | inl q =
              concat (h'-inl i)
                (concat (ap (λ w → swap z (inl w)) (map-⊎-𝟙-inr f fe i q))
                  (concat (swap-eq z (inl (proj₁ (star-value f fe i q))) (inv (proj₂ (star-value f fe i q)))) (inv q)))
            f-hom (inl i) | inr np =
              concat (h'-inl i)
                (concat (ap (λ w → swap z (inl w)) (map-⊎-𝟙-inl f fe i y q))
                  (concat (swap-fix z (inl y) nr (λ r → inl-ne-inr y * r)) (inv q)))
              where
                yq = not-inr-to-inl (f (inl i)) np
                y = proj₁ yq
                q : f (inl i) ≡ inl y
                q = proj₂ yq
                nr : ¬ (z ≡ inl y)
                nr zeq = inl-ne-inr i * (inv (is-equiv-to-injective f fe (concat zeq (inv q))))

        bwd-fwd : (p : Fin (succℕ n) × (Fin n ≃ Fin n)) → bwd (fwd p) ≡ p
        bwd-fwd (z , g) = eq-pair (bwd (fwd (z , g))) (z , g) (p1 , tr-triv p1 p2)
          where
            h : Fin (succℕ n) → Fin (succℕ n)
            h = proj₁ (fwd (z , g))

            he : is-equiv h
            he = proj₂ (fwd (z , g))

            h-inl : (i : Fin n) → h (inl i) ≡ swap z (inl (proj₁ g i))
            h-inl i = concat (concat-≃-apply (⊎-equiv-left g) (transp z) (inl i))
                              (ap (proj₁ (transp z)) (⊎-equiv-left-inl g i))

            h-inr* : h (inr *) ≡ swap z (inr *)
            h-inr* = concat (concat-≃-apply (⊎-equiv-left g) (transp z) (inr *))
                             (ap (proj₁ (transp z)) (⊎-equiv-left-inr g *))

            -- the last point of fwd (z , g) does land on z
            p1 : h (inr *) ≡ z
            p1 = concat h-inr* (swap-inr-fix z)

            -- the permutation extracted back out of fwd (z , g) is g, pointwise
            g-hom : (i : Fin n) → map-⊎-𝟙 h he i ≡ proj₁ g i
            g-hom i with Fin-decidable-eq (succℕ n) z (inl (proj₁ g i))
            g-hom i | inl r = concat (map-⊎-𝟙-inr h he i hp) (inl-inj (concat (proj₂ (star-value h he i hp)) hinr))
              where
                hp : h (inl i) ≡ inr *
                hp = concat (h-inl i) (swap-eq z (inl (proj₁ g i)) r)
                hinr : h (inr *) ≡ inl (proj₁ g i)
                hinr = concat p1 r
            g-hom i | inr nr = map-⊎-𝟙-inl h he i (proj₁ g i) hp
              where
                hp : h (inl i) ≡ inl (proj₁ g i)
                hp = concat (h-inl i) (swap-fix z (inl (proj₁ g i)) nr (λ q → inl-ne-inr (proj₁ g i) * q))

            p2 : ⊎-𝟙-equiv-to-equiv (fwd (z , g)) ≡ g
            p2 = eq-≃ (⊎-𝟙-equiv-to-equiv (fwd (z , g))) g (eq-htpy _ _ g-hom)

-- Corollary: a finite type's type of self-equivalences is finite
finite-to-equiv-finite : {A : Set ℓ} → is-finite A → is-finite (A ≃ A)
finite-to-equiv-finite {A = A} Afin =
  rec-prop-trunc (is-finite (A ≃ A)) (prop-trunc-is-prop _)
    (λ { (k , eA) → η (factorialℕ k , concat-≃ (Fin-fact-equiv-Fin-equiv k) (≃-conj eA)) }) Afin

-- ex 16.2
count-to-retr-count : {A : Set ℓ} {B : Set ℓ₁} → (is-retract-of A B) → count B → count A
count-to-retr-count {A = A} {B = B} (f , (g , gf)) (k , eB) =
  count-equiv ΣBP≃A (subtype-decidable-to-count P P-prop (k , eB) P-dec)
  where
    P : B → Set _
    P b = f (g b) ≡ b

    P-dec : (b : B) → is-decidable (P b)
    P-dec b = count-to-dec-eq (k , eB) (f (g b)) b

    P-prop : (b : B) → is-prop (P b)
    P-prop b = Hedberg (count-to-dec-eq (k , eB)) (f (g b)) b

    ΣBP≃A : Σ B P ≃ A
    ΣBP≃A = fwd , ((bwd , fwd-bwd) , (bwd , bwd-fwd))
      where
        fwd : Σ B P → A
        fwd (b , p) = g b

        bwd : A → Σ B P
        bwd a = f a , ap f (gf a)

        fwd-bwd : fwd ∘ bwd ∼ id
        fwd-bwd a = gf a

        bwd-fwd : bwd ∘ fwd ∼ id
        bwd-fwd (b , p) = eq-pair _ _ (p , proj₁ (P-prop b (tr (λ z → f (g z) ≡ z) p (ap f (gf (g b)))) p))

finite-to-retr-finite : {A : Set ℓ} {B : Set ℓ₁} → is-retract-of A B → is-finite B → is-finite A
finite-to-retr-finite {A = A} AretrB Bfin = rec-prop-trunc (is-finite A) (prop-trunc-is-prop _) (λ cB → η (count-to-retr-count AretrB cB)) Bfin

-- 16.3
-- (a)

-- (not used by finite-fam-to-Π-dec below; a true, self-contained fact kept on its own)
Fin-fam-to-Π-dec : {k : ℕ} {A : Fin k → Set ℓ} → ((i : Fin k) → is-decidable (A i)) → is-decidable ((i : Fin k) → A i)
Fin-fam-to-Π-dec {k = 0ℕ} Adec = inl λ ()
Fin-fam-to-Π-dec {k = succℕ k} {A = A} Adec with Adec (inr *)
Fin-fam-to-Π-dec {k = succℕ k} {A = A} Adec | inr np = inr (λ g → np (g (inr *)))
Fin-fam-to-Π-dec {k = succℕ k} {A = A} Adec | inl p with Fin-fam-to-Π-dec {k = k} (λ i → Adec (inl i))
Fin-fam-to-Π-dec {k = succℕ k} {A = A} Adec | inl A* | inl iAi = inl λ {(inl x) → iAi x
                                                                      ; (inr *) → A*}
Fin-fam-to-Π-dec {k = succℕ k} {A = A} Adec | inl p | inr niAi = inr λ Ai → niAi λ i → Ai (inl i)

finite-fam-to-Π-dec : {I : Set ℓ} {A : I → Set ℓ₁} → is-finite I → ((i : I) → is-decidable (A i)) → is-decidable ((i : I) → A i)
finite-fam-to-Π-dec {I = I} {A = A} Ifin Adec = Π-dec dec-trunc-Q
  where
    Q : Set _
    Q = Σ I (λ i → ¬ (A i))

    Q-count : count I → count Q
    Q-count I-count =
      subtype-decidable-to-count (λ i → ¬ (A i)) (λ i → ¬-prop _) I-count (λ i → ¬-is-decidable (Adec i))

    dec-Q : count I → is-decidable Q
    dec-Q I-count = count-to-dec (Q-count I-count)

    dec-trunc-Q : is-decidable ∥ Q ∥
    dec-trunc-Q =
      rec-prop-trunc (is-decidable ∥ Q ∥) (is-decidable-is-prop (prop-trunc-is-prop _)) (λ cI → dec-trunc (dec-Q cI)) Ifin

    Π-dec : (is-decidable ∥ Q ∥) → is-decidable ((i : I) → A i)
    Π-dec (inl tq) = inr (rec-prop-trunc (¬ ((i : I) → A i)) (¬-prop _) (λ {(i , na) iAi → na (iAi i)}) tq)
    Π-dec (inr ntq) = inl g
      where
        g : (i : I) → A i
        g i with Adec i
        ... | inl p = p
        ... | inr np = ex-falso (ntq (η (i , np)))

-- (b)
is-injective : {A : Set ℓ} {B : Set ℓ₁} → (A → B) → Set _
is-injective {A = A} f = (x y : A) → f x ≡ f y → x ≡ y

emb-to-injective : {A : Set ℓ} {B : Set ℓ₁} → (f : A → B) → is-emb f → is-injective f
emb-to-injective f femb x y fp = proj₁ (equiv-to-inverse (ap f {x} {y}) (femb x y)) fp

finite-to-emb-dec : {I : Set ℓ} {J : Set ℓ₁} → is-finite I → is-finite J → (f : I → J) → is-decidable (is-emb f)
finite-to-emb-dec {I = I} {J = J} Ifin Jfin f = proj₂ (iff-to-iff-decidable f-emb-iff-inj) inj-dec
  where
    f-emb-iff-inj : is-emb f ↔ is-injective f
    f-emb-iff-inj = fwd , bwd
      where
        fwd : is-emb f → is-injective f
        fwd = emb-to-injective f

        bwd : is-injective f → is-emb f
        bwd finj = inj-to-set-is-emb f finj (finite-to-set Jfin)

    pointwise-dec : (x y : I) → is-decidable (f x ≡ f y → x ≡ y)
    pointwise-dec x y = with-decidable-arrow (finite-to-dec-eq Jfin (f x) (f y)) (λ _ → finite-to-dec-eq Ifin x y)

    row-dec : (x : I) → is-decidable ((y : I) → f x ≡ f y → x ≡ y)
    row-dec x = finite-fam-to-Π-dec Ifin (pointwise-dec x)

    inj-dec : is-decidable (is-injective f)
    inj-dec = finite-fam-to-Π-dec Ifin row-dec

-- (c)
finite-to-surj-dec : {I : Set ℓ} {J : Set ℓ₁} → is-finite I → is-finite J → (f : I → J) → is-decidable (is-surj f)
finite-to-surj-dec {I = I} {J = J} Ifin Jfin f = finite-fam-to-Π-dec Jfin tfib-dec
  where
    tfib-dec : (b : J) → is-decidable ∥ fib f b ∥
    tfib-dec b = finite-to-dec-trunc fib-finite
      where
        eq-finite : (i : I) → is-finite (f i ≡ b)
        eq-finite i = count-to-finite (f i ≡ b) (prop-dec-to-count (f i ≡ b) (finite-to-set Jfin (f i) b) (finite-to-dec-eq Jfin (f i) b))

        fib-finite : is-finite (fib f b)
        fib-finite = finite-fam-to-Σ-finite (λ z → f z ≡ b) Ifin eq-finite

-- (d)
finite-to-equiv-dec : {I : Set ℓ} {J : Set ℓ₁} → is-finite I → is-finite J → (f : I → J) → is-decidable (is-equiv f)
finite-to-equiv-dec {I = I} {J = J} Ifin Jfin f = proj₂ (iff-to-iff-decidable f-equiv-iff-emb-surj) emb-surj-dec
  where
    f-equiv-iff-emb-surj : is-equiv f ↔ (is-emb f × is-surj f)
    f-equiv-iff-emb-surj = fwd , bwd
      where
        fwd : is-equiv f → is-emb f × is-surj f
        fwd fe = equiv-to-emb f fe , equiv-to-surj f fe

        bwd : is-emb f × is-surj f → is-equiv f
        bwd (femb , fsurj) = surj-emb-to-equiv f femb fsurj

    emb-surj-dec : is-decidable (is-emb f × is-surj f)
    emb-surj-dec = with-decidable-prod (finite-to-emb-dec Ifin Jfin f) (λ _ → finite-to-surj-dec Ifin Jfin f)

-- 16.4
-- (the converse direction is already finite-to-dec-eq)
surj-finite-dec-eq-to-finite : {A : Set ℓ} {B : Set ℓ₁} {f : A → B} → is-finite A → is-surj f → has-decidable-eq B → is-finite B
surj-finite-dec-eq-to-finite {A = A} {B = B} {f = f} Afin fsurj Bdeceq = rec-prop-trunc (is-finite B) (prop-trunc-is-prop _) from-count Afin
  where
    B-set : is-set B
    B-set = Hedberg Bdeceq

    mere-dec-to-actual : {X : Set ℓ} → ∥ X ∥ → is-decidable X → X
    mere-dec-to-actual tx (inl x) = x
    mere-dec-to-actual tx (inr nx) = ex-falso (rec-prop-trunc Empty (λ x ()) (λ x → nx x) tx)

    from-count : count A → is-finite B
    from-count cA = finite-to-retr-finite (s , ((f , K))) Afin
      where
        fib-dec : (b : B) → is-decidable (fib f b)
        fib-dec b = count-to-dec (subtype-decidable-to-count (λ z → f z ≡ b) (λ a → B-set (f a) b) cA λ x → Bdeceq (f x) b)

        sec-s : (b : B) → fib f b
        sec-s b = mere-dec-to-actual (fsurj b) (fib-dec b)

        s : B → A
        s b = proj₁ (sec-s b)

        K : (b : B) → f (s b) ≡ b
        K b = proj₂ (sec-s b)

-- 16.5
-- (a)
finite-fam-to-Π-finite : {A : Set ℓ} {B : A → Set ℓ₁} → is-finite A → ((x : A) → is-finite (B x)) → is-finite ((x : A) → B x)
finite-fam-to-Π-finite {A = A} {B = B} Afin Bfin = rec-prop-trunc (is-finite ((x : A) → B x)) (prop-trunc-is-prop _) from-counting Afin
  where
    -- the case A = Fin n, by induction on n
    Fin-case : (n : ℕ) → (C : Fin n → Set ℓ₁) → ((i : Fin n) → is-finite (C i)) → is-finite ((i : Fin n) → C i)
    Fin-case 0ℕ C Cfin = η (is-contr-to-count ((λ ()) , λ f → eq-htpy _ _ λ ()))
    Fin-case (succℕ n) C Cfin = equiv-finite-to-finite ((dep-ev-⊎ C) , (⊎-dep-up C)) (finite-to-×-finite (Fin-case n (λ x → C (inl x)) (λ i → Cfin (inl i))) (equiv-finite-to-finite (Π-𝟙 (λ z → C (inr z))) (Cfin (inr *))))

    -- transfer along e : Fin n ≃ A
    from-counting : count A → is-finite ((x : A) → B x)
    from-counting (n , (e , e-equiv)) = equiv-finite-to-finite (precomp-Π e B , is-equiv-to-precomp-Π-is-equiv e e-equiv B) (Fin-case n (λ i → B (e i)) (λ i → Bfin (e i)))

-- (b)
Π-finite-to-finite-fam : {A : Set ℓ} {B : A → Set ℓ₁} → is-finite A → is-finite ((x : A) → B x) → ((x : A) → ∥ B x ∥) → (x : A) → is-finite (B x)
Π-finite-to-finite-fam {A = A} {B = B} Afin Πfin tB a = rec-prop-trunc (is-finite (B a)) (prop-trunc-is-prop _) from-section (finite-choice Afin tB)
  where
    dec-eq : has-decidable-eq A
    dec-eq = finite-to-dec-eq Afin

    from-section : ((y : A) → B y) → is-finite (B a)
    from-section s = finite-to-retr-finite (i , (r , r-i)) Πfin
      where
        -- overwrite s at a, by cases on whether a ≡ y
        upd : B a → (y : A) → is-decidable (a ≡ y) → B y
        upd b y (inl p) = tr B p b
        upd b y (inr np) = s y

        i : B a → (y : A) → B y
        i b y = upd b y (dec-eq a y)

        r : ((y : A) → B y) → B a
        r f = f a

        -- the decision at (a, a) must be inl refl
        upd-a : (b : B a) (d : is-decidable (a ≡ a)) → upd b a d ≡ b
        upd-a b (inl p) = ap (λ p → upd b a (inl p)) prefl
          where
            prefl : p ≡ refl
            prefl = proj₁ (finite-to-set Afin a a p refl)
        upd-a b (inr np) = ex-falso (np refl)

        r-i : (b : B a) → r (i b) ≡ b
        r-i b = upd-a b (dec-eq a a)

-- (c)
≤-finiteℕ : (m n : ℕ) → is-finite (m ≤ℕ n)
≤-finiteℕ m n = count-to-finite (m ≤ℕ n) (prop-dec-to-count (m ≤ℕ n) (≤-propℕ m n) (≤ℕ-is-decidable m n))

-- (ii)
finite-to-Σ≤1-finite : {A : Set ℓ} {B : A → Set ℓ₁} → is-finite A → (Bfin : (a : A) → is-finite (B a))
  → is-finite (Σ A (λ a → card (B a) (is-finite-to-is-finite' (B a) (Bfin a)) ≤ℕ 1ℕ))
finite-to-Σ≤1-finite {A = A} {B = B} Afin Bfin = finite-fam-to-Σ-finite (λ a → c a ≤ℕ 1ℕ) Afin (λ a → ≤-finiteℕ (c a) 1ℕ)
  where
    c : A → ℕ
    c a = card (B a) (is-finite-to-is-finite' (B a) (Bfin a))

-- (iii)
finite-to-Π≥2-finite : {A : Set ℓ} {B : A → Set ℓ₁} → is-finite A → (Bfin : (a : A) → is-finite (B a))
  → is-finite ((x : A) → (2ℕ ≤ℕ card (B x) (is-finite-to-is-finite' (B x) (Bfin x)) → B x))
finite-to-Π≥2-finite {A = A} {B = B} Afin Bfin = finite-fam-to-Π-finite Afin (λ a → finite-to-→-finite (≤-finiteℕ 2ℕ (c a)) (Bfin a))
  where
    c : A → ℕ
    c a = card (B a) (is-finite-to-is-finite' (B a) (Bfin a))

finite-to-dec-eq-Σ≤1-Π≥2-finite : {A : Set ℓ} {B : A → Set ℓ₁} → is-finite ((a : A) → B a) → (Bfin : (a : A) → is-finite (B a)) → is-finite A
  → (has-decidable-eq A) × is-finite (Σ A (λ a → card (B a) (is-finite-to-is-finite' (B a) (Bfin a)) ≤ℕ 1ℕ)) × is-finite ((x : A) → (2ℕ ≤ℕ card (B x) (is-finite-to-is-finite' (B x) (Bfin x)) → B x))
finite-to-dec-eq-Σ≤1-Π≥2-finite Πfin Bfin Afin = finite-to-dec-eq Afin , (finite-to-Σ≤1-finite Afin Bfin , finite-to-Π≥2-finite Afin Bfin)

-- The converse (conditions (i)–(iii) imply A finite) cannot be proved.
--
-- Counterexample (Russell's socks): take A = ℕ and B n with ∥ Fin 2 ≃ B n ∥ for each n,
-- such that Π B is empty (type theory cannot prove a section exists).
--   (i)   ℕ has decidable equality.
--   (ii)  every B n has 2 elements, so Σ_{n} |B n| ≤ 1 is empty, hence finite.
--   (iii) Π_{n} (2 ≤ |B n| → B n) is just Π B, which is empty, hence finite.
-- Π B is also empty, hence finite, and each B n is finite. Yet ℕ is not finite.
--
-- In the proof attempt, this is the case where Π B has a count of 0: with no element
-- of Π B to work from, nothing bounds the size of A.

-- 16.6
-- (a), first for counts
inj-to-≤-count : {X : Set ℓ} {Y : Set ℓ₁} → (cX : count X) → (cY : count Y) → (f : X → Y) → is-injective f → proj₁ cX ≤ℕ proj₁ cY
inj-to-≤-count (n , eX@(eXf , (_ , (rX , RX)))) (m , eY@(eYf , ((sY , SY) , (_ , _)))) f finj = Fin-inj-to-≤ n m g g-inj
  where
    -- f conjugated by the counts
    g : Fin n → Fin m
    g = (proj₁ (inv-≃ eY) ∘ f) ∘ proj₁ eX

    g-inj : is-injective g
    -- x ≡ rX (eXf x) ≡ rX (eXf y) ≡ y, where eXf x ≡ eXf y comes from cancelling eY⁻¹ ≡ sY, then finj
    g-inj x y gp = concat (inv (RX x)) (concat (ap rX q) (RX y))
      where
        q : eXf x ≡ eXf y
        q = finj _ _ (concat (inv (SY _)) (concat (ap eYf gp) (SY _)))

    -- star-value / map-⊎-𝟙-aux / map-⊎-𝟙 (Prop 16.2.1) with is-equiv weakened to is-injective
    star-value-inj : {k l : ℕ} → (e : Fin k ⊎ 𝟙 → Fin l ⊎ 𝟙) → is-injective e
      → (x : Fin k) → e (inl x) ≡ inr * → Σ (Fin l) (λ y → inl y ≡ e (inr *))
    star-value-inj {l = l} e einj x ex* = star-cases (e (inr *)) refl
      where
        -- q remembers which case e (inr *) is in (the "inspect" idiom)
        star-cases : (z : Fin l ⊎ 𝟙) → e (inr *) ≡ z → Σ (Fin l) (λ y → inl y ≡ e (inr *))
        star-cases (inl y) q = y , inv q
        star-cases (inr *) q = ex-falso (inl-ne-inr x * (einj (inl x) (inr *) (concat ex* (inv q))))

    restrict-aux : {k l : ℕ} → (e : Fin k ⊎ 𝟙 → Fin l ⊎ 𝟙) → is-injective e
      → (x : Fin k) → (u : Fin l ⊎ 𝟙) → e (inl x) ≡ u → Fin l
    restrict-aux e einj x (inl u) exu = u
    restrict-aux e einj x (inr *) ex* = proj₁ (star-value-inj e einj x ex*)

    restrict : {k l : ℕ} → (e : Fin k ⊎ 𝟙 → Fin l ⊎ 𝟙) → is-injective e → Fin k → Fin l
    restrict e einj x = restrict-aux e einj x (e (inl x)) refl

    -- stated for general u, u' so that you can pattern match on them
    restrict-aux-inj : {k l : ℕ} → (e : Fin k ⊎ 𝟙 → Fin l ⊎ 𝟙) → (ei : is-injective e)
      → (x x' : Fin k) → (u u' : Fin l ⊎ 𝟙) → (p : e (inl x) ≡ u) → (p' : e (inl x') ≡ u')
      → restrict-aux e ei x u p ≡ restrict-aux e ei x' u' p' → x ≡ x'
    restrict-aux-inj e einj x x' (inl u) (inl u') exu ex'u' resp = inl-inj (einj (inl x) (inl x') (concat exu (concat (ap inl resp) (inv ex'u'))))
    restrict-aux-inj e einj x x' (inl u) (inr *) exu ex'u' resp = ex-falso (inl-ne-inr x * (einj (inl x) (inr *) (concat exu (concat (ap inl resp) (proj₂ (star-value-inj e einj x' ex'u'))))))
    restrict-aux-inj e einj x x' (inr *) (inl u') exu ex'u' resp = ex-falso (inl-ne-inr x' * (einj (inl x') (inr *) (concat ex'u' (concat (ap inl (inv resp)) (proj₂ (star-value-inj e einj x exu))))))
    restrict-aux-inj e einj x x' (inr *) (inr *) exu ex'u' resp = inl-inj (einj (inl x) (inl x') (concat exu (inv ex'u')))

    restrict-inj : {k l : ℕ} → (e : Fin k ⊎ 𝟙 → Fin l ⊎ 𝟙) → (ei : is-injective e)
      → is-injective (restrict e ei)
    restrict-inj e einj x x' resp = restrict-aux-inj e einj x x' (e (inl x)) (e (inl x')) refl refl resp

    -- the case of standard finite types, by induction on k then cases on l
    Fin-inj-to-≤ : (k l : ℕ) → (h : Fin k → Fin l) → is-injective h → k ≤ℕ l
    Fin-inj-to-≤ 0ℕ l h hinj = 0ℕ-leℕ l
    Fin-inj-to-≤ (succℕ k) 0ℕ h hinj = ex-falso (h (inr *))
    Fin-inj-to-≤ (succℕ k) (succℕ l) h hinj = Fin-inj-to-≤ k l (restrict h hinj) (restrict-inj h hinj)

-- (a), as stated in the book: X, Y finite with cardinalities proj₁ Xfin, proj₁ Yfin
inj-to-≤-finite : {X : Set ℓ} {Y : Set ℓ₁} → (Xfin : is-finite' X) → (Yfin : is-finite' Y) → (f : X → Y) → is-injective f → proj₁ Xfin ≤ℕ proj₁ Yfin
inj-to-≤-finite (n , u) (m , v) f finj =
  rec-prop-trunc (n ≤ℕ m) (≤-propℕ n m)
    (λ eX → rec-prop-trunc (n ≤ℕ m) (≤-propℕ n m) (λ eY → inj-to-≤-count (n , eX) (m , eY) f finj) v) u

-- (b) Pigeonhole principle, first for counts
pigeonhole-count : {X : Set ℓ} {Y : Set ℓ₁} → (cX : count X) → (cY : count Y) → (f : X → Y) → (proj₁ cY <ℕ proj₁ cX) → ∥ Σ X (λ x → Σ X (λ x' → ¬ (x ≡ x') × (f x ≡ f x'))) ∥
pigeonhole-count {X = X} {Y = Y} cX@(n , eX) cY@(m , eY) f m<n = main collision-dec
  where
    -- the type of collisions
    Collision : Set _
    Collision = Σ X (λ x → Σ X (λ x' → ¬ (x ≡ x') × (f x ≡ f x')))

    -- the two factors of the fibre, each a decidable proposition, hence counted
    ne-count : (x x' : X) → count (¬ (x ≡ x'))
    ne-count x x' = prop-dec-to-count (¬ (x ≡ x')) (¬-prop (x ≡ x')) (¬-is-decidable (count-to-dec-eq (n , eX) x x'))

    fib-eq-count : (x x' : X) → count (f x ≡ f x')
    fib-eq-count x x' = prop-dec-to-count (f x ≡ f x') (finite-to-set (η (m , eY)) (f x) (f x')) (count-to-dec-eq (m , eY) (f x) (f x'))

    collision-count : count Collision
    collision-count = count-to-Σ-count (λ x → Σ X (λ x' → ¬ (x ≡ x') × f x ≡ f x')) (n , eX) λ x → count-to-Σ-count (λ x' → ¬ (x ≡ x') × f x ≡ f x') (n , eX) λ x' → count-to-×-count (ne-count x x') (fib-eq-count x x')

    collision-dec : is-decidable Collision
    collision-dec = count-to-dec collision-count

    -- no collision means f is injective
    no-collision-to-inj : ¬ Collision → is-injective f
    no-collision-to-inj nc x x' p with count-to-dec-eq cX x x'
    ... | inl q = q
    ... | inr nq = ex-falso (nc (x , (x' , (nq , p))))

    -- the main proof: case on collision-dec, using inj-to-≤-count and <-to-≱ in the inr case
    main : is-decidable Collision → ∥ Collision ∥
    main (inl c) = η c
    main (inr nc) = ex-falso (<-to-≱ m n m<n (inj-to-≤-count cX cY f (no-collision-to-inj nc)))

-- (b), as stated in the book
pigeonhole-finite : {X : Set ℓ} {Y : Set ℓ₁} → (Xfin : is-finite' X) → (Yfin : is-finite' Y) → (f : X → Y) → (proj₁ Yfin <ℕ proj₁ Xfin) → ∥ Σ X (λ x → Σ X (λ x' → ¬ (x ≡ x') × (f x ≡ f x'))) ∥
pigeonhole-finite (n , u) (m , v) f m<n =
  rec-prop-trunc _ (prop-trunc-is-prop _)
    (λ eX → rec-prop-trunc _ (prop-trunc-is-prop _) (λ eY → pigeonhole-count (n , eX) (m , eY) f m<n) v) u

-- (c) an embedding ℕ ↪ Fin k would restrict to an injection Fin (succℕ k) → Fin k
ℕ-nemb-Fin : (k : ℕ) → ¬ (ℕ ↪ Fin k)
ℕ-nemb-Fin k (f , femb) = succ-≰-selfℕ k (inj-to-≤-count (count-Fin (succℕ k)) (count-Fin k) (λ x → f (Fin-to-ℕ _ x))
  (λ x y p → Fin-to-ℕ-injective (succℕ k) x y (emb-to-injective f femb _ _ p)))

-- 16.7
-- (a) an embedding X → X on a counted X is surjective: it cannot miss a point b,
--     otherwise X ↪ X ∖ {b} and X ∖ {b} ⊎ 𝟙 ↪ X contradict 16.6 (a)
endo-emb-to-¬¬-surj-count : {X : Set ℓ} → count X → (f : X → X) → is-emb f → ¬ (is-surj f) → Empty
endo-emb-to-¬¬-surj-count {X = X} cX@(n , eX) f femb nsurj = case-on (count-to-dec miss-count)
  where
    dec-eq : has-decidable-eq X
    dec-eq = count-to-dec-eq cX

    -- as tfib-dec in finite-to-surj-dec
    fib-dec : (b : X) → is-decidable ∥ fib f b ∥
    fib-dec b = finite-to-dec-trunc (η (count-to-Σ-count (λ a → f a ≡ b) cX
      (λ x → prop-dec-to-count (f x ≡ b) (finite-to-set (η cX) (f x) b) (dec-eq (f x) b))))

    Miss : X → Set _
    Miss b = ¬ ∥ fib f b ∥

    miss-count : count (Σ X Miss)
    miss-count = count-to-Σ-count Miss cX (λ x → prop-dec-to-count (Miss x) (¬-prop ∥ fib f x ∥) (¬-is-decidable (fib-dec x)))

    -- if b is missed, compare X with X ∖ {b} using 16.6 (a) twice, via g : X → NE b and h : NE b ⊎ 𝟙 → X
    NE : X → Set _
    NE b = Σ X (λ x → ¬ (x ≡ b))

    g : (b : X) → Miss b → X → NE b
    g b nb x = f x , λ fxb → nb (η (x , fxb))

    g-inj : (b : X) → (nb : Miss b) → is-injective (g b nb)
    g-inj b nb x y p = emb-to-injective f femb x y (proj₁ (pair-eq _ _ p))

    h : (b : X) → NE b ⊎ 𝟙 → X
    h b (inl x) = proj₁ x
    h b (inr *) = b

    h-inj : (b : X) → is-injective (h b)
    h-inj b (inl (x , nx)) (inl (y , ny)) p =
      ap inl (eq-pair _ _ (p , proj₁ (¬-prop (y ≡ b) (tr (λ x₁ → ¬ (x₁ ≡ b)) p nx) ny)))
    h-inj b (inl (x , nx)) (inr *) p = ex-falso (nx p)
    h-inj b (inr *) (inl (y , ny)) p = ex-falso (ny (inv p))
    h-inj b (inr *) (inr *) p = refl

    -- match the count of NE b as a pair so that the count of NE b ⊎ 𝟙 has cardinality succℕ k
    finish : (b : X) → Miss b → count (NE b) → Empty
    finish b nb cNE@(k , eNE) = succ-≰-selfℕ k (≤-transℕ {succℕ k} {n} {k}
      (inj-to-≤-count (count-to-⊎-count cNE (is-contr-to-count (* , λ {* → refl}))) cX (h b) (h-inj b))
      (inj-to-≤-count cX cNE (g b nb) (g-inj b nb)))

    case-on : is-decidable (Σ X Miss) → Empty
    case-on (inl (b , nb)) = finish b nb
      (subtype-decidable-to-count (λ x → ¬ (x ≡ b)) (λ x → ¬-prop _) cX (λ x → ¬-is-decidable (dec-eq x b)))
    case-on (inr nS) = nsurj (λ b → surj-at b (fib-dec b))
      where
        -- split on the decision for b: either ∥ fib f b ∥ holds, or b is a missed point
        surj-at : (b : X) → is-decidable ∥ fib f b ∥ → ∥ fib f b ∥
        surj-at b (inl t) = t
        surj-at b (inr nt) = ex-falso (nS (b , nt))

-- case on the decision in a helper: a `with` on finite-to-surj-dec directly is very slow to check
finite-endo-emb-to-equiv-aux : {X : Set ℓ} → is-finite X → (f : X → X) → is-emb f → is-decidable (is-surj f) → is-equiv f
finite-endo-emb-to-equiv-aux Xfin f femb (inl fsurj) = surj-emb-to-equiv f femb fsurj
finite-endo-emb-to-equiv-aux Xfin f femb (inr nfsurj) =
  ex-falso (rec-prop-trunc Empty (λ x ()) (λ cX → endo-emb-to-¬¬-surj-count cX f femb nfsurj) Xfin)

finite-endo-emb-to-equiv : {X : Set ℓ} → is-finite X → (f : X → X) → is-emb f → is-equiv f
finite-endo-emb-to-equiv Xfin f femb = finite-endo-emb-to-equiv-aux Xfin f femb (finite-to-surj-dec Xfin Xfin f)

is-Dedekind-finite : (X : Set ℓ) → (is-set X) → Set _
is-Dedekind-finite X _ = (f : X → X) → is-emb f → is-equiv f

-- (b)
-- the counted case: a section s of f, which is an equivalence by (a), makes f an equivalence by 3-for-2
finite-endo-surj-to-equiv-count : {X : Set ℓ} → is-finite X → count X → (f : X → X) → is-surj f → is-equiv f
finite-endo-surj-to-equiv-count {X = X} Xfin cX f fsurj = 3-for-2-f-h-to-g id f s (λ x → inv (K x)) (is-equiv-id _) s-equiv
  where
    -- mere inhabitation of a decidable type gives an element (as in surj-finite-dec-eq-to-finite)
    mere-dec-to-actual : {Y : Set ℓ} → ∥ Y ∥ → is-decidable Y → Y
    mere-dec-to-actual t (inl x) = x
    mere-dec-to-actual t (inr nx) = ex-falso (rec-prop-trunc Empty empty-prop (λ y → nx y) t)

    fib-dec : (b : X) → is-decidable (fib f b)
    fib-dec b = count-to-dec (count-to-Σ-count (λ a → f a ≡ b) cX λ x → prop-dec-to-count (f x ≡ b) (Hedberg (count-to-dec-eq cX) (f x) b) (count-to-dec-eq cX (f x) b))

    -- not called sec, which is already defined in ch09
    fib-pt : (b : X) → fib f b
    fib-pt b = fib-pt-helper (fib-dec b)
      where
        fib-pt-helper : is-decidable (fib f b) → fib f b
        fib-pt-helper (inl x) = x
        fib-pt-helper (inr nx) = ex-falso (rec-prop-trunc Empty empty-prop nx (fsurj b)) 

    s : X → X
    s b = proj₁ (fib-pt b)

    K : (b : X) → f (s b) ≡ b
    K b = proj₂ (fib-pt b)

    s-inj : is-injective s
    s-inj x y p = concat (inv (K x)) (concat (ap f p) (K y))

    s-equiv : is-equiv s
    s-equiv = finite-endo-emb-to-equiv Xfin s (inj-to-set-is-emb s s-inj (finite-to-set Xfin))

finite-endo-surj-to-equiv : {X : Set ℓ} → is-finite X → (f : X → X) → is-surj f → is-equiv f
finite-endo-surj-to-equiv Xfin f fsurj = surj-emb-to-equiv f femb fsurj
  where
    finj : is-injective f
    finj x y p = helper (finite-to-dec-eq Xfin x y)
      where
        helper : is-decidable (x ≡ y) → x ≡ y
        helper (inl q) = q 
        helper (inr nq) = ex-falso (rec-prop-trunc Empty empty-prop (λ cX → nq (is-equiv-to-injective f (finite-endo-surj-to-equiv-count Xfin cX f fsurj) p)) Xfin)

    femb : is-emb f
    femb = inj-to-set-is-emb f finj (Hedberg (finite-to-dec-eq Xfin))

-- 16.8
-- precomposition with an equivalence is an equivalence of function types
precomp-equiv : {A : Set ℓ} {B : Set ℓ₁} → A ≃ B → (C : Set ℓ₂) → (B → C) ≃ (A → C)
precomp-equiv e C = precomp (proj₁ e) C , precomp-equiv-to-equiv e C

-- the construction for X = 𝟚, where pattern matching on true / false computes
→-⊎-equiv𝟚 : (A : Set ℓ) → (B : Set ℓ₁) → (𝟚 → A ⊎ B) ≃ ((𝟚 → A) ⊎ ((𝟚 × (A × B)) ⊎ (𝟚 → B)))
→-⊎-equiv𝟚 A B = fwd , ((bwd , fwd-bwd) , (bwd , bwd-fwd))
  where
    -- a function out of 𝟚 from its values at false and true
    pair2 : {C : Set ℓ₂} → C → C → 𝟚 → C
    pair2 c d false = c
    pair2 c d true = d

    -- case on the values at false and true; the middle summand records which point goes to B
    fwd-aux : A ⊎ B → A ⊎ B → (𝟚 → A) ⊎ ((𝟚 × (A × B)) ⊎ (𝟚 → B))
    fwd-aux (inl x) (inl x') = inl (pair2 x x')
    fwd-aux (inl x) (inr y) = inr (inl (true , (x , y)))
    fwd-aux (inr y) (inl x) = inr (inl (false , (x , y)))
    fwd-aux (inr y) (inr y') = inr (inr (pair2 y y'))

    fwd : (𝟚 → A ⊎ B) → (𝟚 → A) ⊎ ((𝟚 × (A × B)) ⊎ (𝟚 → B))
    fwd f = fwd-aux (f false) (f true)

    bwd : (𝟚 → A) ⊎ ((𝟚 × (A × B)) ⊎ (𝟚 → B)) → 𝟚 → A ⊎ B
    bwd (inl g) x = inl (g x)
    bwd (inr (inl (true , (a , b)))) true = inr b
    bwd (inr (inl (false , (a , b)))) true = inl a
    bwd (inr (inl (true , (a , b)))) false = inl a
    bwd (inr (inl (false , (a , b)))) false = inr b
    bwd (inr (inr g)) x = inr (g x)

    pair2-eta : {C : Set ℓ₂} → (g : 𝟚 → C) → pair2 (g false) (g true) ≡ g
    pair2-eta g = eq-htpy _ _ λ { false → refl ; true → refl }

    -- two functions out of 𝟚 are equal when they agree at false and at true (for bwd-fwd-aux)
    eq-fun𝟚 : {C : Set ℓ₂} → (g h : 𝟚 → C) → g false ≡ h false → g true ≡ h true → g ≡ h
    eq-fun𝟚 g h pf pt = eq-htpy _ _ λ { false → pf ; true → pt }

    -- fwd ∘ bwd ∼ id: case on the element of the target
    fwd-bwd : (y : (𝟚 → A) ⊎ ((𝟚 × (A × B)) ⊎ (𝟚 → B))) → fwd (bwd y) ≡ y
    fwd-bwd (inl f) = ap inl (pair2-eta f)
    fwd-bwd (inr (inl (true , (a , b)))) = refl
    fwd-bwd (inr (inl (false , (a , b)))) = refl
    fwd-bwd (inr (inr g)) = ap (inr ∘ inr) (pair2-eta g)

    -- general u, v with f false ≡ u and f true ≡ v, so that u and v can be matched on
    bwd-fwd-aux : (f : 𝟚 → A ⊎ B) (u v : A ⊎ B) → f false ≡ u → f true ≡ v → bwd (fwd-aux u v) ≡ f
    bwd-fwd-aux f (inl a) (inl x) p q = eq-fun𝟚 (bwd (fwd-aux (inl a) (inl x))) f (inv p) (inv q)
    bwd-fwd-aux f (inl a) (inr y) p q = eq-fun𝟚 (bwd (fwd-aux (inl a) (inr y))) f (inv p) (inv q)
    bwd-fwd-aux f (inr b) (inl x) p q = eq-fun𝟚 (bwd (fwd-aux (inr b) (inl x))) f (inv p) (inv q)
    bwd-fwd-aux f (inr b) (inr y) p q = eq-fun𝟚 (bwd (fwd-aux (inr b) (inr y))) f (inv p) (inv q)

    -- bwd ∘ fwd ∼ id
    bwd-fwd : (f : 𝟚 → A ⊎ B) → bwd (fwd f) ≡ f
    bwd-fwd f = bwd-fwd-aux f (f false) (f true) refl refl

-- the exercise: X is a 2-element type, i.e. comes with a counting Fin 2ℕ ≃ X (Definition 16.1.1);
-- recode →-⊎-equiv𝟚 along 𝟚 ≃ Fin 2ℕ ≃ X
→-⊎-equiv-2 : (A : Set ℓ) → (B : Set ℓ₁) → {X : Set ℓ₂} → Fin 2ℕ ≃ X → (X → A ⊎ B) ≃ ((X → A) ⊎ ((X × (A × B)) ⊎ (X → B)))
→-⊎-equiv-2 A B {X} e = concat-≃ (precomp-equiv e' (A ⊎ B)) (concat-≃ (→-⊎-equiv𝟚 A B) (inv-≃ rhs))
  where
    -- the transfer: X ≃ 𝟚, then the four types that mention X are recoded one by one
    e' : 𝟚 ≃ X
    e' = concat-≃ 𝟚-≃-Fin2 e

    rhs : ((X → A) ⊎ ((X × (A × B)) ⊎ (X → B))) ≃ ((𝟚 → A) ⊎ ((𝟚 × (A × B)) ⊎ (𝟚 → B)))
    rhs = concat-≃ (⊎-equiv-left (precomp-equiv e' A)) (⊎-equiv-right (concat-≃ (⊎-equiv-left (×-equiv-left (inv-≃ e'))) (⊎-equiv-right (precomp-equiv e' B))))

-- a corollary, not the exercise itself: for X merely equivalent to Fin 2ℕ (X : BS 2) there merely is such an equivalence
→-⊎-equiv-2-mere : (A : Set ℓ) → (B : Set ℓ₁) → {X : Set ℓ₂} → ∥ Fin 2ℕ ≃ X ∥ → ∥ (X → A ⊎ B) ≃ ((X → A) ⊎ ((X × (A × B)) ⊎ (X → B))) ∥
→-⊎-equiv-2-mere A B = map-prop-trunc (→-⊎-equiv-2 A B)
