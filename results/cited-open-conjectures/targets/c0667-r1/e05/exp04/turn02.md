```python
from math import isqrt
from collections import Counter

# Screen every site against the stronger target g/G_n > 1873, slightly
# above the certified minimum at n=35. Record precisely what remains.
H = 1873
def ceildiv(a,b):
    return -(-a//b)

def comparator(n):
    return max(((j-1)**(n-2*j-2),j) for j in range(3,(n-2)//2+1))

def screen(n,k,m,d,i,M):
    if k <= 2:
        # R <= sqrt(u)+1/sqrt(u), using the following rational upper u.
        # k=0: Lemma 4.3 with one off-spine edge. k=1: spine value 1,
        # pendant values 1/Rcap, at cap 1+sqrt(2). k=2: cap 51/20;
        # hubs 1, other spine vertices c=1/(cap-1-1/cap), leaves
        # at a hub 1/cap and the bridge leaf c/cap. These are positive
        # supersolutions (a nonhub cannot be adjacent to both hubs).
        a,b = [(5,3),(18,5),(43,10)][k]
        D = d+2*m+1+(m==0)
        # Var=sum_{v<w} p_v^2 p_w^2 (f_v-f_w)^2. Along each path use
        # Cauchy and Lemma 6.4 at Rcap on its two sides of each edge.
        # Sum_{v,w across e} p_v p_w <= n/4 by Cauchy.
        # Hence g >= 4(1-1/u)^2 u^{-(D-1)/2}/(n D).
        return 16*(a-b)**4*b**(D-1)*M > (H*n*D)**2*a**(D+3)

    # Delete the hubs; leftover norm < 103/50 by Lemma 4.3 (one
    # off-path edge). R >= sqrt(k+2). If g >= 1/1000 we already win.
    # Otherwise ||S'(x)|| <= K on [lambda2,R] by (2.7); the two
    # coupling columns have disjoint supports and norm^2 <= k+2.
    t = isqrt(10**8*(k+2))-20610
    K = 1+ceildiv(10**8*(k+2),t*t)
    # R <= sqrt(k+4) for k>=4, or sqrt(8) for k=3, using the same c
    # supersolution as for k=2. Thus q^{-2} < u below.
    u = k+2+(k==3)
    # S(lambda2) has largest eigenvalue 0. S(R) has smallest 0,
    # hence K*g >= max(2b, |S11-S22|).  2b >= q^(d-1).
    if M > (H*K)**2*u**(d-1):
        return True
    # At R=q+1/q put y=q^2. The arm excess is q^(2m+1)*A and
    # the bridge excess is q^(2i+1)*V, where
    # A=(1-y)^2/((1-y^(m+1))(1-y^(m+2)))
    # V=(1-y^(d-2i))/D0,
    # D0=(1+y)(1-y^d)-y(1-y^i)(1-y^(d-i))/(1-y).
    # D0 <= 1+y^3 and >= 1-y²/(1-y)-(1+y)y³.
    # y<2/5 always; y<1/3 when m>=1, since the right hub has a
    # subtree with k leaves and two 2-edge arms. For i<=m:
    # V-A >= (1-y)/(1+y³)-1/((1+y)(1+y+y²)) > y/4.
    # For i>m, m>=1: A-yV >= 4/9-54/127 > 1/64.
    # For i>m, m=0: A=1/(1+y); the bounds at y=2/5 give >1/64.
    # For k>=4, y<27/100, improving A-yV to >1/5.
    if i < m:
        # V-y*A >= (1-y)/(1+y³)-y > 1/8 for y<=2/5.
        C,ex = 8,2*i+1
    elif i == m:
        C,ex = 4,2*i+3
    else:
        C,ex = (5 if k>=4 else 64),2*m+1
    return M > (C*H*K)**2*u**ex

rows = {}
left = Counter()
total = screened = 0
for n in range(35,200):
    M,win = comparator(n)
    assert M > (1000*H)**2
    nr = ng = 0
    for k in range((n-6)//2+1):
        for m in range((n-6)//2-k+1):
            d = n-2*k-2*m-3
            # m first when admissible; then every other site on weaker half.
            imax=(d-1)//2
            seq = ([m] if 1<=m<=imax else []) + [i for i in range(1,imax+1) if i!=m]
            for i in seq:
                nr += 1
                if screen(n,k,m,d,i,M):
                    ng += 1
                else:
                    left[k] += 1
    rows[n] = (nr, nr-ng)
    total += nr
    screened += ng
print("Total, certified >1873, remaining:", total, screened, total-screened)
print("Remaining by k:",sorted(left.items()))
print("Remaining by n:",[(n,r) for n,(_,r) in rows.items() if r])
```
