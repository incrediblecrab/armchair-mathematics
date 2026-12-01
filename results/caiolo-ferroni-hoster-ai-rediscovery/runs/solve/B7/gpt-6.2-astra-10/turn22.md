```python
from functools import lru_cache
import random, numpy as np, sympy as sp, time
# Large-q search using a chordal graph with perfect elimination order.
# Layer i consists of e_i + span{e_j : j<i adjacent to i}.
# For a triangular frame g, a word in reverse flag order can add i when
# g^{-1}[already used, earlier neighbors of i] has full column rank.
# Compute generic ranks by disjoint paths in the support DAG (exact).
def words(N):
    n=len(N);ALL=(1<<n)-1;bits=max(32,n*n.bit_length())
    @lru_cache(None)
    def link(J,T):
        J&=~T  # WRONG to drop intersections without reserving them;
        # use separate recursion below
    @lru_cache(None)
    def rout(J,T):
        if not J:return True
        if J.bit_count()>T.bit_count():return False
        # process the largest vertex of J union T. If source and sink
        # coincide it can link to itself (truncate/switch paths).
        k=(J|T).bit_length()-1;u=1<<k
        if T&u:return rout(J&~u,T^u)
        h=N[k]&~J
        while h:
            v=h&-h;h-=v
            if rout((J^u)|v,T):return True
        return False
    @lru_cache(None)
    def possible(S):
        H=ALL^S;out=[]
        while H:
            u=H&-H;H-=u;k=u.bit_length()-1
            if rout(N[k],S&(u-1)):out.append((u,k))
        return out
    @lru_cache(None)
    def dp(S,last,down):
        if S==ALL:return 1
        z=0
        for u,k in possible(S):
            if k<last:
                if not down:z+=dp(S|u,k,True)<<bits
            else:z+=dp(S|u,k,False)
        return z
    v=sum(dp(u,k,True) for u,k in possible(0));mask=(1<<bits)-1;g=[]
    while v:g.append(v&mask);v>>=bits
    return tuple(g)
x=sp.symbols('x')
@lru_cache(None)
def bad(g):
    if len(g)<3:return False
    if len(g)==3:return g[1]**2<4*g[2]*g[0]
    rr=np.roots(g[::-1])
    if max(abs(z.imag) for z in rr)<1e-7:return False
    p=sp.Poly.from_list(g[::-1],x)
    return sum(m for _,m in p.intervals())<p.degree()
rng=random.Random(938421);start=time.monotonic()
for z in range(25000):
    n=rng.randrange(9,24)
    N=[];mode=z%4
    for i in range(n):
        if i==0:nb=0
        elif mode==0:
            # band graphs with changing clique sizes
            k=rng.choice([rng.randrange(i),i-1,i-1]);cl=N[k]|(1<<k)
            nb=cl if rng.random()<.65 else cl & rng.getrandbits(i)
        elif mode==1:
            k=rng.choice([max(0,i-2),i-1]);nb=N[k]|(1<<k)
            if rng.random()<.30:nb &= rng.getrandbits(i)
        elif mode==2:
            k=rng.randrange(i);cl=N[k]|(1<<k)
            nb=cl if rng.random()<.93 else 0
        else:
            k=i-1;nb=N[k]|(1<<k)
            if rng.random()<.35:nb &= -(1<<rng.randrange(i))
        N.append(nb)
    # cap the search when the chordal graph is very sparse.
    if sum(k.bit_count() for k in N)<.23*n*(n-1):continue
    g=words(tuple(N))
    if bad(g):
        print("Chordal large-field candidate",z,N,g,flush=True);break
    if time.monotonic()-start>210:print("time stop",z,bad.cache_info());break
else:print("no chordal obstruction",bad.cache_info())
```

