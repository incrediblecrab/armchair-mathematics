```python
from functools import lru_cache
from itertools import product
from math import comb, gcd
from time import monotonic
import numpy as np

def direct(n, runs):
    pts = [((a+3*j)%n, h) for a,h,l in runs for j in range(l)]
    assert len(pts) == len(set(pts)) == 2*n-1
    d = np.zeros((n+1,n,n), dtype=object)
    d[0,0,0] = 1
    for x,y in pts:
        d[1:] += np.roll(d[:-1], (x,y), axis=(1,2))
    return int(d[n,0,0])

# A reproducible 12-run control with nonconstant offsets.
control = [(r+3*((c+2*z)%5), t+3*z, 2+int(4*c+z<5))
           for c,(r,t) in enumerate(((0,0),(1,0),(0,1))) for z in range(4)]
print("control n=15, runs (a,h,L), exact 15-point zero-sum count:",
      control, direct(15,control), flush=True)

class Found(Exception):
    pass

def search(n, balanced, deadline):
    m,N,S = n//3,3*n,2*n-1
    cap = (1<<((n+1)*N))-1
    ry,rx = cap//((1<<n)-1),cap//((1<<N)-1)
    ym = [((1<<(n-y))-1)*ry for y in range(n)]
    xm = [((1<<(N-s*n))-1)*rx for s in range(3)]
    units = [u for u in range(1,n,3) if gcd(u,n)==1]
    minsecond = {h for h in range(n) if all(u*h%n>=h for u in units)}
    @lru_cache(None)
    def data(p,l):
        r,h = divmod(p,n)
        masks = [0,0,0]
        ops = []
        for j in range(1,l+1):
            y,s = j*h%n,j*r%3
            width = j*(l-j)
            typ = 2 if width>=m-1 else int(2*width>=m-1)
            bit = 1<<((n-j)*N+(-s%3)*n+(-y%n))
            for z in range(typ+1):
                masks[z] |= bit
            ops.append((y,s,j*N,typ))
        return masks,ops

    def shift(v,y,s,off):
        if not v:
            return 0
        if y:
            lo=v&ym[y]
            v=(lo<<y)|((v^lo)>>(n-y))
        if s:
            lo=v&xm[s]
            v=(lo<<(s*n))|((v^lo)>>(N-s*n))
        return (v<<off)&cap

    def advance(D,ops):
        a,b,w = aa,bb,ww = D
        for y,s,off,typ in ops:
            sa=shift(a,y,s,off)
            aa |= sa
            sb=sa if typ else shift(b,y,s,off)
            bb |= sb
            ww |= sa if typ==2 else (shift(b,y,s,off) if typ else shift(w,y,s,off))
        return aa,bb,ww

    calls=leaves=extra=offnodes=0
    def resolve(seq):
        nonlocal leaves,extra,offnodes
        leaves+=1
        # Exact max W at each length and quotient sum, if the fast sufficient
        # test did not settle the leaf.
        d=np.full((n+1,3,n),-10000,dtype=np.int32)
        d[0,0,0]=0
        for c,h,r,l in seq:
            nd=d.copy()
            for j in range(1,l+1):
                np.maximum(nd[j:],np.roll(d[:-j],(j*r,j*h),axis=(1,2))+j*(l-j),
                           out=nd[j:])
            d=nd
        if d[n,0,0]>=m-1:
            extra+=1
            return
        L=[l for c,h,r,l in seq]
        short=[i for i,l in enumerate(L) if l<m]
        free=short[1:]
        checks=[[] for _ in range(len(free)+1)]
        tail=[sum(L[i:]) for i in range(len(L)+1)]
        def gen(i,t,hx,bx,w,k):
            if i==len(L):
                if t==n and hx%n==0 and bx%3==0:
                    co=tuple(k[z]%m for z in free)
                    depth=max((j+1 for j,v in enumerate(co) if v),default=0)
                    checks[depth].append((bx//3,w,co[:depth]))
                return
            c,h,r,l=seq[i]
            for j in range(max(0,n-t-tail[i+1]),min(l,n-t)+1):
                nw=w+j*(l-j)
                if nw<m-1:
                    gen(i+1,t+j,hx+j*h,bx+j*r+3*(j*(j-1)//2),nw,k+(j,))
        if d[n,0,0]>=0:
            gen(0,0,0,0,0,())
        def offsets(us):
            nonlocal offnodes
            offnodes+=1
            if offnodes%2048==0 and monotonic()>deadline:
                raise TimeoutError
            for b,w,co in checks[len(us)]:
                if (-b-sum(u*j for u,j in zip(us,co)))%m<=w:
                    return
            if len(us)<len(free):
                for v in range(m):
                    offsets(us+(v,))
            else:
                U=dict(zip(free,us))
                runs=[(r+3*U.get(i,0),h,l) for i,(c,h,r,l) in enumerate(seq)]
                z=direct(n,runs)
                assert z==0,(runs,z)
                print("COUNTEREXAMPLE n, runs (a,h,L), direct count:",n,runs,z,flush=True)
                raise Found
        offsets(())

    def choose(a,b):
        return comb(a,b) if 0<=b<=a else 0
    def raw(R):
        supports=72*(choose(3*m,R)-3*choose(2*m,R)+3*choose(m,R))
        if balanced:
            ways=comb(R,S%R)
        else:
            ways=sum((-1)**j*comb(R,j)*choose(S-1-m*j,R-1) for j in range(R+1))
        return supports*ways

    # Colors are named in order of first appearance. When 3 does not divide
    # m, any affine transformation of tags lifts by CRT, acting identically
    # mod m and fixing the stride (3,0). Otherwise use only triangular tag
    # transformations: four possible normalized ordered height patterns.
    patterns=[(0,1,0)] if gcd(m,3)==1 else [(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
    completed=[]
    startR=8 if balanced else 6
    try:
        for R in range(startR,min(12,3*m)+1):
            rawR=raw(R)
            q,e=divmod(S,R)
            for T in patterns:
                X=(0,0,1) if T[0]!=T[1] else (0,1,0)
                heights=[range(t,n,3) for t in T]
                def dfs(seq,D,used,full,colors,remaining,lmax):
                    nonlocal calls
                    i=len(seq)
                    slots=R-i
                    if 3-colors>slots:
                        return
                    lo=max(1,(remaining+slots-1)//slots)
                    hi=min(lmax,remaining-slots+1)
                    lengths=(q+int(i<e),) if balanced else range(hi,lo-1,-1)
                    for l in lengths:
                        if not lo<=l<=hi:
                            continue
                        for c in range(min(colors+1,3)):
                            if l==m and full[c]>=2:
                                # Three full cells of this tag: take all three.
                                continue
                            # After the first two distinguished runs, equal
                            # lengths can be sorted by (color,height).
                            if i>=3 and seq[-1][3]==l and c<seq[-1][0]:
                                continue
                            for h in ((0,) if i==0 else heights[c]):
                                if i==1 and h not in minsecond:
                                    continue
                                if i>=3 and seq[-1][3]==l and c==seq[-1][0] and h<=seq[-1][1]:
                                    continue
                                p=X[c]*n+h
                                if (used>>p)&1:
                                    continue
                                calls+=1
                                if calls%4096==0 and monotonic()>deadline:
                                    raise TimeoutError
                                masks,ops=data(p,l)
                                a,b,w=D
                                if (w&masks[0]) or (b&masks[1]) or (a&masks[2]):
                                    continue
                                newcolors=max(colors,c+1)
                                ss=seq+((c,h,X[c],l),)
                                if slots==1:
                                    if newcolors==3:
                                        assert remaining==l
                                        resolve(ss)
                                    continue
                                ff=full
                                if l==m:
                                    ff=tuple(v+int(j==c) for j,v in enumerate(full))
                                dfs(ss,advance(D,ops),used|(1<<p),ff,newcolors,remaining-l,l)
                dfs((),(1,0,0),0,(0,0,0),0,S,m)
            completed.append((R,rawR))
        status="COMPLETE"
    except TimeoutError:
        status="PARTIAL at R="+str(R)
    print(status, "balanced" if balanced else "arbitrary positive lengths",
          "three independent tags; n",n,"completed (runs,raw layouts)",completed,
          "prefixes / residual leaves / extra wide / offset nodes",
          (calls,leaves,extra,offnodes),"counterexamples 0",flush=True)
    data.cache_clear()
    return status=="COMPLETE"

end=monotonic()+249
try:
    done=set()
    for n,sec in ((9,12),(15,32)):
        if search(n,False,min(end,monotonic()+sec)):
            done.add(n)
    for n in (15,21,27,33,39,45):
        if n not in done and monotonic()<end:
            search(n,True,min(end,monotonic()+16))
    for n,sec in ((21,48),(27,35),(33,29),(39,25),(45,25)):
        if monotonic()<end:
            search(n,False,min(end,monotonic()+sec))
except Found:
    pass
```
