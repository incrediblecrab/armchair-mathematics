[
  {
    "idea": "Settle (k,q)=(22,7) with an explicit 26-circuit instead of running the proposed exhaustive searches.",
    "why": "The sextic square-root census and all the cyclic-prefix searches test the same existence question. A 13-shear witness settles this pair more cheaply than any census.",
    "compute": "Over F7 take w=(3,4,2,5,1,2,5,5,5,3,1,2,4). Put Y=X². Multiplying its alternating shears starting with U gives C/X=3Y²+4Y³+5Y⁴+3Y⁵ and B/X=Y²+6Y³+4Y⁴+Y⁵+Y⁶. Thus B+2C=X¹³ exactly. Append (5,1,1,3,4,4,6,3,6,6,4,4,2), obtained by dividing odd-indexed entries of w by 2 and multiplying even-indexed entries by 2.",
    "progress_signal": "The tail is the inverse half-product modulo X¹³, so all 26 nonzero increments return the zero edge under (1). The lower bound gives girth 26 at both k=21 and k=22. This favors equality; it is not a general proof."
  },
  {
    "idea": "Settle (28,7) with the two-root 32-circuit; drop the proposed exhaustive searches at this pair.",
    "why": "One 16-shear multiplication replaces both the 6·7⁷ modular-root cases and the matching-table join.",
    "compute": "Take w=(1,5,1,5,6,3,2,1,6,2,3,4,5,1,5,2) over F7. With Y=X² its half-product has D=1+Y+3Y²+4Y³+6Y⁴+4Y⁵+3Y⁶+Y⁷ and A=D+2Y⁸. Append −w termwise, in the same order.",
    "progress_signal": "A−D=2X¹⁶ certifies closure. Directly in (1), just before the last pair the endpoints are L=(5,3,3,6,0,…) and R=(2,0,…); the increments (−5,−2) return both to zero. Girth is 32 at k=27,28."
  },
  {
    "idea": "Move the unrestricted odd-half census to (22,11), a field not settled at this dimension by the supplied log.",
    "why": "This retains a route to an actual counterexample. There are 16,105,100 denominator–scalar pairs, and unlike a block search, an exhaustive zero count would decide nonexistence.",
    "compute": "Enumerate degree-six A with A(0)=1 and g in F11*. Solve R²=Y¹²+4/(gY) modulo A. Factor A, lift every unit root at each prime power, and combine by CRT. Since gY¹³+4 is squarefree in characteristic 11, a shared prime gives root zero at exponent one and no root at higher exponents. Reduce c=(R+Y⁶)/2 modulo A and keep monic quintics. Set C=Xc, B=gX(Y⁶−c), D=(1+BC)/A. Count only matrices that peel to I in 13 nonzero alternating shears.",
    "progress_signal": "Stop on a surviving half and replay its 26 increments under (1). Otherwise publish integer counts by factorization type, including repeated factors: a verified total of zero would certify g(D(22,11))>26. No count is asserted here."
  },
  {
    "idea": "Use rotation with multiplicative scaling to certify both (68,13) and (44,17).",
    "why": "In each case rotation kills every positive-order matching sum except one, so one matrix product at X=1 suffices. The proposed 256-pair search over F17 is unnecessary.",
    "compute": "For (q,d,b,c)=(13,12,−1,8) or (17,8,1,11), concatenate the d triples 2ʲ(1,b,c), j=0,…,d−1, into Z. Write T_X(z)=[[X,z],[1,0]]. The ordered products of T_1 over Z are respectively [[11,5],[12,3]] and [[11,12],[12,7]], both of trace 1 in their fields. Since 2 has order d, only the d-edge matching sum could survive, and trace 1 makes it zero. Set w₁=1 and wᵢ₊₁=1/(Zᵢwᵢ) for i<3d.",
    "progress_signal": "The vanishing perfect-matching sum gives the required negative wrap weight. The half-products satisfy A−D=−X³⁶ over F13 and A−D=13X²⁴ over F17. Appending −w gives girths 72 at k=67,68 and 48 at k=43,44, respectively."
  },
  {
    "idea": "Extend the characteristic-two marked-block family to n=(2ʲ−1)r+R, with r and R powers of two.",
    "why": "A trace recurrence certifies infinitely many dimensions without enumeration, including odd half-lengths not obtained by doubling a closed word.",
    "compute": "Choose nonzero a,b with a+b=1. Let S(d)=[[dX,1],[1,0]], K=S(a)S(1)^(r−1), L=S(b)S(1)^(R−1), and s=2ʲ−1. The marked-block identities give tr K=aXʳ, tr L=bXᴿ and tr(KL)=tr K·tr L. Cayley–Hamilton then gives tr(KˢL)=bXᴿ F_(s+1)(aXʳ)=aˢbXⁿ, since F₀=0, F₁=1, Fᵢ₊₁=T Fᵢ+Fᵢ₋₁ and F_(2ʲ)=T^(2ʲ−1).",
    "progress_signal": "Repeating the increment word twice gives I modulo Xⁿ. For example, in F4 take a²+a+1=0, b=a+1 and w=(a,a,a,b,127 copies of 1). Its trace is bX¹³¹, certifying girth 262 at (258,4)."
  },
  {
    "idea": "Merge the five-weight substitutions into one construction, with certificates over F11 and F19.",
    "why": "Both use the same block (a−u,u,1,t,1), with t²+3t+1=0 and a=−2−t. Consecutive blocks have effective matching weights t·uᵢ(a−uᵢ₊₁), multiplying the seed half-length by five.",
    "compute": "Over F11 use t=2 and u=4·(9,9,4,7,2,4,6); over F19 use t=3 and u=(13,15,6,15,10). Concatenate the blocks into Z. The F11 effective weights are 32 times (9,10,1,1,1,5,6), whose positive-order matching sums are 33,231,275. The F19 weights are (18,18,1,9,11), with sums 57,551. All vanish in the respective fields. Recover w₁=1, wᵢ₊₁=1/(Zᵢwᵢ).",
    "progress_signal": "The exact half-identities are B+8C=7X³⁵ over F11 and B+6C=12X²⁵ over F19. Append w with odd entries divided and even entries multiplied by 8 or 6, respectively. This gives girth 70 at (65,11),(66,11) and 50 at (45,19),(46,19)."
  },
  {
    "idea": "Triple the two-mark seed over F4 using an explicit orbit, giving n=3(2ʲ+1) for every j≥1.",
    "why": "The orbit works symbolically, so no fixed-point search or small-field exception list is needed. The certificates also work in every field containing F4.",
    "compute": "Take a²+a+1=0, b=a² and m=2ʲ+1. The length-m seed has cyclic weights (1,a,1,…,1,b) and monomial trace Xᵐ. The orbit (b,b,a,…,a) realizes these weights as tᵢ(1+tᵢ₊₁). Hence Z=(a,b,1)²(b,a,1)^(m−2), with powers denoting concatenation, has trace X^(3m). Recover w₁=1, wᵢ₊₁=1/(Zᵢwᵢ).",
    "progress_signal": "Here Zₙwₙ=a and B+aC=bXⁿ. The odd-half completion certifies girth 2n at k=2n−4; for j=6 this is g(D(386,4))=390."
  },
  {
    "idea": "Triple the known F7 length-11 seed over F49 by taking a fixed point outside the base field.",
    "why": "Every step is an invertible Möbius map over F7. A nonrational fixed point therefore gives an entire orbit avoiding 0, −1 and infinity.",
    "compute": "Use z=(4,6,2,3,2,5,3,5,6,5,1), of trace X¹¹. The maps b↦−1−zᵢ/b compose to (2b+3)/(4b+4). Start at b₁=t with t²+4t+1=0; its discriminant 5 is nonsquare in F7. Iterate and concatenate (−1−bᵢ,bᵢ,1) into Z. The effective weights are exactly z, giving trace X³³. Recover w₁=1, wᵢ₊₁=1/(Zᵢwᵢ), and h=Z₃₃w₃₃.",
    "progress_signal": "The identity B+hC=(∏wᵢ)X³³ gives a 66-step return by the odd-half completion, certifying girth 66 at (61,49) and (62,49)."
  },
  {
    "idea": "Keep the 12-letter F4 substitution as a method for arbitrary monomial-trace seeds, not as a separate claim for (3092,4).",
    "why": "That proposed example already follows by doubling the j=7 tripling certificate twice. The distinct benefit is a substitution that needs no Möbius orbit.",
    "compute": "Take t²+t+1=0, u=(1,t²,1+t,1,t), and replace each d by (d,u,1,reverse(u)). For S(d)=[[dX,1],[1,0]], the block product P₀ satisfies P₀²=I and (P₀)₂₁=tX¹¹. In the basis (e₁,P₀e₁), the d-block is therefore [[dtX¹²,1],[1,0]]: substitution replaces X by tX¹² in the seed trace.",
    "progress_signal": "For a distinct example, substitute into the length-131 marked word above with a=t. Its trace t²X¹³¹ becomes tX¹⁵⁷². Repeating the substituted word twice gives I modulo X¹⁵⁷², certifying girth 3144 at (3140,4)."
  }
]
