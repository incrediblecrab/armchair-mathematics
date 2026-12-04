```python
from fractions import Fraction as F
from math import comb

# Test whether the computed hulls have enough variance slack to exclude
# *arbitrarily many* further disjoint mux gates, even with nonliteral selectors.
# For selector mean s and arm means a,b, putting p=(1+s)/2, q=1-p,
# Var(out) = p*(1-a²) + q*(1-b²) + pq*(a-b)².
# The arm contributions to W cost at most max(B_a,B_b) and the selector
# contribution costs B_s, where W_i² <= B_i*(1-m_i²).
Q = 1024
H = {
    1: [(0,1024),(1024,0)],
    2: [(512,1024),(1024,0)],
    3: [(0,1536),(768,768),(1024,0)],
    4: [(384,1536),(896,512),(1024,0)],
    5: [(0,1920),(256,1792),(384,1664),(640,1280),(960,320),(1024,0)],
    6: [(64,2048),(320,1920),(544,1600),(800,960),(992,192),(1024,0)],
    7: [(0,2432),(288,2144),(560,1680),(672,1408),(768,1120),(896,672),(1008,112),(1024,0)],
    8: [(144,2432),(280,2336),(336,2256),(528,1872),(592,1712),(728,1344),(784,1152),
        (888,736),(952,448),(1016,64),(1024,0)],
    9: [(28,2628),(60,2612),(96,2584),(336,2344),(368,2296),(504,2064),(560,1928),
        (708,1484),(772,1260),(840,1008),(868,884),(952,464),(984,288),(1020,36),(1024,0)],
    10: [(120,2680),(138,2676),(170,2660),(238,2612),(266,2584),(294,2544),(310,2520),
         (328,2488),(522,2100),(570,1980),(672,1704),(714,1560),(830,1096),(878,880),
         (912,720),(926,644),(986,284),(1002,180),(1022,20),(1024,0)],
    11: [(14,2850),(48,2840),(62,2834),(86,2822),(104,2808),(321,2591),(330,2580),
         (370,2520),(455,2375),(469,2347),(504,2262),(512,2242),(521,2217),(676,1752),
         (724,1584),(792,1332),(820,1208),(908,768),(940,592),(957,495),(964,450),
         (1004,170),(1012,110),(1023,11),(1024,0)]
}
# The ellipse w² <= B(1-m²) is convex, so checking hull vertices suffices.
B = {0:F(0)}
for d, pts in H.items():
    B[d], m, w = max((F(w*w, Q*Q-m*m),m,w) for m,w in pts if m<Q)
    print("budget",d,"sharp ellipse cost",B[d],"at",(m,w),"slack",d-B[d])
    assert B[d] <= d - int(d>=4)
# Above degree 11 a mux has D = ds + max(da,db). One summand is >= 6,
# hence pays at least one unit of slack. This gives B[D]<=D-1 inductively.
# For comparison, compute the exact support function for arbitrary unbiased
# literal-selector layers above budget 11. With slope t the two arms see
# slopes t-1 and t+1, since the selector contributes |a-b|/2.
def support(t):
    return max(w+abs(t)*m for m,w in H[11])
for k in (0,1,2,4,8,16,32):
    best = F(sum(comb(k,j)*support(1+2*j-k) for j in range(k+1)), Q*2**k)
    assert best**2 <= 11+k
    print("literal mux layers",k,"exact max(W+|m|)",best)
```
