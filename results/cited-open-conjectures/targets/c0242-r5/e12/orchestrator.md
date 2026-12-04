{
  "action": "deepen",
  "reason": "At 8217 the zero asymmetry seed forces actual Boolean values, not just reflected equalities. This reduces the first full four-equation join to at most 196,608 entries per half and four Boolean lifts per match. The evidence still favors the conjecture.",
  "hypothesis": {
    "idea": "Every profile at 8217 of degree at most 8213 is constant. First force F(0),…,F(8) and F(4106),…,F(4111) to one common value; complement to make it zero.",
    "why": "Put p=2053 and U_i=Σ_j (−1)^j C(4,j)F(jp+i), 0≤i≤5. Its second differences vanish mod p and lift since |U_i|≤8. The seed gives U_i≡U_{5−i} mod 4, so its integer slope is divisible by four; its range over five steps forces slope zero. Write A=F(0)=F(3), B=F(1)=F(2). The 37-progressions give F(4107)=A and F(4108)=B. Comparing U_1,U_2 mod 4 yields F(4)+A≡2B, forcing F(4)=A=B. Comparing U_0,U_2 then forces F(5)=F(4106)=A. Reflection gives the central block. Finally T_i=F(8209+i)−F(i)=F(8−i)−F(i) has vanishing fifth differences mod 8209, which lift. Antisymmetry makes T at most cubic. Its zeros at 3,4,5 imply T_0=10T_2, hence T vanishes since |T_i|≤1. This gives the full prefix.",
    "compute": "For P=4099 form V_i=F(i)−2F(P+i)+F(2P+i), 0≤i≤19. Meet in the middle on all four congruences Δ^16 V(t)=0 mod P, t=0,…,3. Each half has at most 4^7·2²·3 entries. Outside i=9,10 a fixed zero endpoint makes each V_i uniquely decodable; at those two indices the middle bit is zero, giving at most two lifts each. Join the lifts against the four mod-8191 rows, then extend by descending primes. Certify any surviving nonconstant support with all four exact integer moments."
  }
}
