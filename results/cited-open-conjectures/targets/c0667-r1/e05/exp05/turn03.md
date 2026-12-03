```python
from functools import lru_cache
from math import isqrt
from time import monotonic

# Follow the original allocation (k,m)=(7,8) through every remaining
# order. Use common rejection thresholds for all (b,s) at each order.
def sweep(n):
    k, m, L = 7, 8, n-16
    js = range(3, (n-2)//2+1)
    M = {j:(j-1)**(n-2*j-2) for j in js}
    seedj = max(js, key=M.get)
    Q = 1 << (M[seedj].bit_length()//2 + 56)
    W = Q << 48
    E = 8*(n+1)**2

    @lru_cache(maxsize=24)
    def path(p):
        # t_r=p_{r-2}(x)/p_{r-1}(x), u_r=1/p_{r-1}(x), x=p/Q.
        # For x>=2 both lie in [0,1]. Scaled downward approximants:
        # errors <=r and <=r(r+1), respectively, by induction.
        X = p << 48
        t, u = [0,0], [0,W]
        for r in range(1,n-1):
            t.append(W*W//(X-t[-1]))
            u.append(u[-1]*t[-1]//W)
        return t,u

    def neg(diag, off, shift):
        # Negative inertia; split at any rounded-to-zero off-diagonal.
        prev, cur, last, ans = 0,1,1,0
        for i,v in enumerate(diag):
            z = off[i-1] if i else 0
            if not z:
                prev,cur,last = 0,1,1
            prev,cur = cur,(v+shift)*cur-z*z*prev
            if cur:
                sg = 1 if cur>0 else -1
                ans += sg != last
                last = sg
        return ans

    def direct(h,dist,p):
        a = [0]*(1+sum(dist))
        i = 0
        for j,v in enumerate(h):
            a[i] = v
            if j<len(dist): i += dist[j]
        z = min(p & -p,Q)
        t2,q2 = (p//z)**2,(Q//z)**2
        prev,cur,last,ans = 0,1,1,0
        for v in a:
            prev,cur = cur,(t2-v*q2)*cur-t2*q2*prev
            if cur:
                sg = 1 if cur>0 else -1
                ans += sg != last
                last = sg
        return ans

    def above(h,dist,p):
        assert p>0
        if p<2*Q:
            return direct(h,dist,p)
        t,u = path(p)
        diag = [(p<<48)-v*(Q*W)//p for v in h]
        off = []
        for i,d in enumerate(dist):
            diag[i] -= t[d]
            diag[i+1] -= t[d]
            off.append(u[d])
        # Every row error sum is <E, hence the exact scaled Schur
        # matrix lies between the integer matrix shifted by +/- E I.
        a = neg(diag,off,E)
        if a==neg(diag,off,-E):
            return a
        return direct(h,dist,p)

    def anchor(j):
        return isqrt(j*j*Q*Q//(j-1))

    def isolate(h,dist,lo,hi,tol):
        assert above(h,dist,lo)>=2 and above(h,dist,hi)==0
        roots=[]
        for rank in (1,2):
            a,b=lo,hi
            while b-a>tol:
                p=(a+b)//2
                if above(h,dist,p)>=rank: a=p
                else: b=p
            roots.append((a,b))
        (a,b),(c,d)=roots
        return a-d,b-c

    # For equal j-leaf endpoints, lambda*=j/sqrt(j-1) lies between
    # the top two roots: the two path Schur factors have opposite
    # signs there (t_L-u_L < 1/sqrt(j-1) < t_L+u_L).
    def comet(j):
        return (j,j),(n-2*j-1,)
    p = anchor(seedj)
    step = Q//isqrt(M[seedj])+2
    h,dist = comet(seedj)
    G0 = isolate(h,dist,p-step,p+step+1,max(1,step>>44))
    assert 0<G0[0]<=G0[1] and n*n*G0[1]<Q
    # j=0,1 are paths; j=2 is the double fork. Their gaps exceed
    # 1/n^2 by the elementary formulas in the paper.
    cg = {seedj:G0}
    for j in js:
        if j==seedj: continue
        p = anchor(j)
        h,dist = comet(j)
        lo,hi = p-G0[1],p+1+G0[1]
        if above(h,dist,hi)>0 or above(h,dist,lo)<2: continue
        cg[j] = isolate(h,dist,lo,hi,max(1,G0[1]>>44))
    gu = min(g[1] for g in cg.values())
    cw = [j for j,g in cg.items() if g[0]<=gu]
    G = min(g[0] for g in cg.values()),gu
    assert len(cw)==1

    # Seed with a central extra leaf. The scale estimate only speeds
    # bracketing; exact counts decide when the bracket is sufficient.
    p = anchor(k)
    d=L//2
    seed=(1,L-d)
    h,dist=(k,1,k),(d,L-d)
    step=max(2,Q//isqrt(6**(L-1)))
    while above(h,dist,p+step+1)>0 or above(h,dist,p-step)<2:
        step*=2
        assert p>step
    sg = isolate(h,dist,p-step,p+step+1,max(1,step>>45))
    trees = {seed:sg}
    cut = sg[1]
    # Removing the middle hub gives two endpoint brooms of loads <=7.
    # Each has radius <7/sqrt(6), by the geometric supersolution along
    # its finite handle. Thus lambda2 <= (p+1)/Q for every split.
    # Every split also contains the left 7-leaf broom with L-edge
    # handle. Verify a COMMON lower bound on lambda1 using that broom.
    step=cut
    while above((k,0),(L,),p-step)==0:
        step*=2
        assert p>step
    Rlo=p-step
    lo,hi=Rlo-cut,p+1+cut
    tested=0
    for b in range(1,m):
        for s in range(1,L):
            tested+=1
            if (b,s)==seed: continue
            h,dist=(k,b,m-b),(L-s,s)
            if above(h,dist,hi)>0 or above(h,dist,lo)<2: continue
            trees[b,s]=isolate(h,dist,lo,hi,max(1,cut>>44))
    bu=min(g[1] for g in trees.values())
    B=min(g[0] for g in trees.values()),bu
    bw=sorted(key for key,g in trees.items() if g[0]<=bu)
    ratio=(B[0]*10**6//G[1],-(-B[1]*10**6//G[0]))
    def box(g):
        return g[0]*(1<<72)//Q,-(-g[1]*(1<<72)//Q)
    return tested,cw[0],bw,B[0]>G[1],ratio,box(B),box(G)

start=monotonic()
rows={}
for n in range(21,200):
    rows[n]=sweep(n)
    num,j,bw,loss,r,B,G=rows[n]
    L=n-16
    central=sorted({(1,L//2),(1,L-L//2)})
    if bw!=central or not loss or n in (21,28,35,42,60,80,100,125,150,175,199):
        print(n,"comet",j,"best (b,s)",bw,"strict loss",loss,
              "10^6 ratio",r,"2^72 gap boxes",B,G,flush=True)
    if n%25==0: print("through",n,"seconds",round(monotonic()-start,1),flush=True)
rmin=min(row[4][1] for row in rows.values())
print("total",sum(row[0] for row in rows.values()),
      "all strict",all(row[3] for row in rows.values()),
      "closest orders",[(n,row[4]) for n,row in rows.items() if row[4][0]<=rmin],
      "noncentral orders",[n for n,row in rows.items() if row[2]!=sorted(
          {(1,(n-16)//2),(1,(n-15)//2)})],flush=True)
```
