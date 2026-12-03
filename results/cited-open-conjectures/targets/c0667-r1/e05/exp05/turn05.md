```python
from functools import lru_cache
from math import comb, isqrt
from time import monotonic

# Complete the same split family for 46..199. Turn 4 handled k != c.
# Here the endpoint loads are both k, the interior load is b, and
# d <= s are the two path distances, normalized by reflection.
def solve(n):
    js = range(3, (n-2)//2+1)
    M = {j:(j-1)**(n-2*j-2) for j in js}
    j0 = max(js, key=M.get)
    Q = 1 << (M[j0].bit_length()//2 + 72)
    W = Q << 48
    E = 8*(n+1)**2

    @lru_cache(maxsize=48)
    def path(p):
        # Scaled lower approximants to t_i=P_{i-2}/P_{i-1}
        # and u_i=1/P_{i-1}. At x>=2, errors in W units are
        # at most i and i(i+1), from the two updates below.
        X = p << 48
        t,u = [0,0],[0,W]
        for i in range(1,n-1):
            t.append(W*W//(X-t[-1]))
            u.append(u[-1]*t[-1]//W)
        return t,u

    def neg(diag,off,shift):
        prev,cur,last,count = 0,1,1,0
        for i,v in enumerate(diag):
            z = off[i-1] if i else 0
            if not z:
                prev,cur,last = 0,1,1
            prev,cur = cur,(v+shift)*cur-z*z*prev
            if cur:
                sg = 1 if cur>0 else -1
                count += sg != last
                last = sg
        return count

    def above(h,dist,p):
        assert p >= 2*Q
        t,u = path(p)
        diag = [(p<<48)-v*(Q*W)//p for v in h]
        off = []
        for i,r in enumerate(dist):
            diag[i] -= t[r]
            diag[i+1] -= t[r]
            off.append(u[r])
        # Every absolute row error sum is < E.
        cnt = neg(diag,off,E)
        if cnt == neg(diag,off,-E):
            return cnt
        # Exact full-path leading-minor fallback.
        a = [0]*(1+sum(dist))
        i = 0
        for j,v in enumerate(h):
            a[i] = v
            if j<len(dist): i += dist[j]
        z = min(p & -p,Q)
        t2,q2 = (p//z)**2,(Q//z)**2
        prev,cur,last,cnt = 0,1,1,0
        for v in a:
            prev,cur = cur,(t2-v*q2)*cur-t2*q2*prev
            if cur:
                sg = 1 if cur>0 else -1
                cnt += sg != last
                last = sg
        return cnt

    def anchor(k):
        return isqrt(k*k*Q*Q//(k-1))

    def gap(h,dist,lo,hi,tol,cut=None):
        if above(h,dist,hi)>0 or above(h,dist,lo)<2:
            return None
        a,c = lo,lo
        b,d = hi,hi
        while max(b-a,d-c)>tol:
            p,q = (a+b)//2,(c+d)//2
            cp = above(h,dist,p)
            cq = cp if q==p else above(h,dist,q)
            if cp: a=p
            else: b=p
            if cq>=2: c=q
            else: d=q
            if cut is not None and a-d>cut:
                return None
        return a-d,b-c

    # Every comet j>=3 straddles j/sqrt(j-1); j<=2 has gap >1/n^2.
    p = anchor(j0)
    w = Q//isqrt(M[j0])+2
    g0 = gap((j0,j0),(n-2*j0-1,),p-w,p+1+w,max(1,w>>55))
    assert g0 and 0<g0[0] and n*n*g0[1]<Q
    cg = {j0:g0}
    for j in js:
        if j==j0: continue
        p,w = anchor(j),g0[1]
        g = gap((j,j),(n-2*j-1,),p-w,p+1+w,max(1,w>>55),w)
        if g is not None: cg[j]=g
    G = min(g[0] for g in cg.values()),min(g[1] for g in cg.values())
    cw = [j for j,g in cg.items() if g[0]<=G[1]]
    assert len(cw)==1

    # Feasible seed: equal endpoint loads and one extra central leaf.
    k = cw[0]
    L = n-2*k-2
    d,s = L//2,(L+1)//2
    p,w = anchor(k),Q//isqrt((k-1)**(L-1))+2
    while True:
        g = gap((k,1,k),(d,s),p-w,p+1+w,max(1,w>>55))
        if g is not None: break
        w *= 2
    seed = (k,1,d,s)
    best = {seed:g}
    cut = g[1]
    assert 0<cut and 10**9*cut<Q  # also beats every unequal endpoint by turn 4

    # Lower bound for every k>=3: write z=1/sqrt(k-1), x*=k*z.
    # Deleting the middle leaves two finite brooms of radius <x*, so
    # lambda2<x*. From the nearer endpoint use trial values z^i for
    # i=0..d, 1/x* on its k leaves, and z^d/x* on one middle leaf
    # and the first forward neighbor. Other values are zero.
    # The Rayleigh numerator for A-x*I is z^(2d)*(2/x*-z);
    # squared norm <4. Thus g > (k-2)/(4*k*(k-1)^(d+1/2)).
    # For k<=2 deletion gives lambda2<=2 and Lemma 5.1 or its
    # radius-at-most-two classification gives g>min(1/162,1/n^2).
    checked = 0
    for k in range(3,(n-4)//2+1):
        p = anchor(k)
        maxd = (n-2*k-2)//2
        for d in range(maxd,0,-1):
            if (k-2)**2*Q**2 >= 16*k*k*(k-1)**(2*d+1)*cut**2:
                break
            for b in range(1,n-2*k-2*d):
                s = n-2*k-b-1-d
                assert s>=d
                key = (k,b,d,s)
                if key==seed: continue
                checked += 1
                # Both ranked roots must be within cut of x* for a
                # competing tree, since the trial and deletion straddle x*.
                g = gap((k,b,k),(d,s),p-cut,p+1+cut,max(1,cut>>54),cut)
                if g is not None:
                    best[key]=g
                    cut=min(cut,g[1])
    B = min(g[0] for g in best.values()),min(g[1] for g in best.values())
    bw = [key for key,g in best.items() if g[0]<=B[1]]
    ratio = B[0]*10**6//G[1],-(-B[1]*10**6//G[0])
    def box(g):
        e = Q.bit_length()-g[1].bit_length()+60
        return e,g[0]*(1<<e)//Q,-(-g[1]*(1<<e)//Q)
    return cw[0],bw,B[0]>G[1],ratio,checked,box(B),box(G)

start = monotonic()
rows = {}
for n in range(46,200):
    rows[n] = solve(n)
    j,bw,loss,r,c,B,G = rows[n]
    central = len(bw)==1 and bw[0][1]==1 and bw[0][3]-bw[0][2]<=1
    if not central or not loss or n in (46,50,75,100,125,150,175,199):
        print(n,"comet",j,"best (k,b,d,s)",bw,"loss",loss,
              "10^6 ratio",r,"(e,lo,hi) for 2^e*g:",B,G,
              "sec",round(monotonic()-start,1),flush=True)

def orbits(n):
    return (comb(n-2,4)+comb((n-2)//2,2))//2
def equal(n):
    return sum(n-2*k-1-2*d for k in range(1,(n-4)//2+1)
               for d in range(1,(n-2*k-2)//2+1))
print("21..45 all parameter orbits",sum(map(orbits,range(21,46))))
print("46..199 equal endpoint orbits",sum(map(equal,range(46,200))))
print("21..199 total parameter orbits",sum(map(orbits,range(21,200))))
print("46..199 direct candidates besides seeds",sum(row[4] for row in rows.values()),
      "all strictly lose",all(row[2] for row in rows.values()))
rmin = min(row[3][1] for row in rows.values())
print("46..199 smallest ratio contenders",[(n,row[3]) for n,row in rows.items()
                                          if row[3][0]<=rmin])
print("46..199 noncentral or nonunique",[(n,row[1]) for n,row in rows.items()
      if len(row[1])!=1 or row[1][0][1]!=1 or row[1][0][3]-row[1][0][2]>1])
print("endpoint k runs (first n, family k, comet k):",[(n,row[1][0][0],row[0])
      for n,row in rows.items() if n==46 or (row[1][0][0],row[0])!=
      (rows[n-1][1][0][0],rows[n-1][0])],flush=True)
```
