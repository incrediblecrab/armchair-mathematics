```python
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import permutations, product
from math import factorial, gcd, prod
from time import monotonic
import numpy as np

def extend(J, C, seeds, limit=34, seconds=130):
    S = J+C
    m, n = len(J), len(S)
    zero = (0,)*n
    adj = [tuple(j for j in range(n) if (j<m)!=(i<m)) for i in range(n)]
    def step(v,i,k):
        return v[:i]+(k+sum(v[j] for j in adj[i])-v[i],)+v[i+1:]
    def key(v):
        return tuple(sorted(v[:m]))+tuple(sorted(v[m:]))
    def orbit(v):
        return factorial(m)*factorial(n-m)//prod(
            factorial(k) for part in (v[:m],v[m:]) for k in Counter(part).values())
    @lru_cache(maxsize=180000)
    def act(v,i):
        return step(v,i,int(i>=m))

    # Orbit of the singular weight with stabilizer W_J identifies right cosets.
    seedkeys=defaultdict(set)
    for name,raw in seeds:
        c=zero
        for s in reversed(raw):
            i=S.index(s)
            d=act(c,i)
            if d[i]>c[i]:
                c=d
        seedkeys[key(c)].add(name)

    # Short reflections give a monotone lower bound on d_w(e)=d_w(x).
    layer={tuple(int(i==j) for j in range(n)) for i in range(n)}
    roots=set(layer)
    for _ in range(5):
        layer={p for b in layer for i in range(n)
               if (p:=step(b,i,0))[i]>b[i]}-roots
        roots.update(layer)
    states=[zero]+[tuple(sum(b)*z for z in b) for b in sorted(roots)]
    nr=len(roots)
    ids={c:i for i,c in enumerate(states)}
    rows=[]
    for c in states:
        row=[]
        for i in range(n):
            d=step(c,i,1)
            if d[i]>=c[i]:
                d=c
            if d not in ids:
                ids[d]=len(states)
                states.append(d)
            row.append(ids[d])
        rows.append(row)
    T=np.array(rows,dtype=np.intp).T.copy()
    initial=np.array([not any(c[m:]) for c in states],dtype=bool)
    def bound(f):
        return int(f[1:nr+1].sum())
    assert bound(initial)==m

    @lru_cache(maxsize=100000)
    def real(b):
        if sum(b)==1:
            return True
        p=tuple(2*b[i]-sum(b[j] for j in adj[i]) for i in range(n))
        if sum(u*v for u,v in zip(b,p))!=2:
            return False
        i=next((i for i in range(n) if p[i]>0),None)
        return i is not None and b[i]>=p[i] and real(b[:i]+(b[i]-p[i],)+b[i+1:])

    @lru_cache(maxsize=100000)
    def root(c):
        k=reduce(gcd,c,0)
        if not k or k*k!=sum(c[m:]):
            return None
        b=tuple(v//k for v in c)
        return b if real(b) else None

    def inspect(c,word):
        L=m+len(word)
        pts,ids,parent,B=[zero],{zero:0},[None],{}
        for s in word[::-1]:
            i=S.index(s)
            for p in range(len(pts)):
                v=act(pts[p],i)
                if v in ids:
                    continue
                assert v[i]>pts[p][i]
                h=len(pts)
                ids[v]=h
                pts.append(v)
                parent.append((p,i))
                b=root(v)
                if b is not None:
                    B[h]=b
                    if m+len(B)>L:
                        return None
        assert c in ids and m+len(B)==L
        hits={tag for p in pts for tag in seedkeys.get(key(p),())}
        if not hits:
            return None
        # Work with projected deletions of reduced minimum representatives;
        # every internal reflection contributes one of the m constant edges.
        down,words,deg,up=[()],[""],[m]*len(pts),set()
        for v,(p,i) in enumerate(parent[1:],1):
            words.append(S[i]+words[p])
            ds=(p,)+tuple(ids[act(pts[k],i)] for k in down[p])
            assert len(set(ds))==len(ds)==len(words[v])
            assert all(len(words[k])<len(words[v]) for k in ds)
            down.append(ds)
            deg[v]+=len(ds)
            for k in ds:
                deg[k]+=1
            if 0 in ds:
                up.add(v)
        assert up==B.keys() and deg[0]==min(deg)==L
        elig=[v for v,b in B.items()
              if all(2*b[i]<=sum(b[j] for j in adj[i]) for i in range(m))]
        pos=[v for v,d in enumerate(deg) if d>L]
        survivors=[v for v in elig if deg[v]>L]
        z=min(pos,key=lambda v:(len(words[v]),words[v]),default=None)
        if z is not None:
            # Verify witness and eligible degrees independently by root lines,
            # and check maximality of each *actual* product t*x on regular rho.
            def rho_word(word):
                p=zero
                for s in word:
                    p=step(p,S.index(s),1)
                return p
            xinv=rho_word(J)
            for v,b in B.items():
                tpoint=tuple(sum(b)*a for a in b)
                for s in J:
                    tpoint=step(tpoint,S.index(s),1)
                maximal=all(step(tpoint,i,1)[i]<tpoint[i] for i in range(m))
                assert maximal==(v in elig)
                if maximal:
                    assert tpoint==rho_word(words[v]+J)
            for h in {0,z,*elig}:
                p=pts[h]
                pair=[int(i>=m)-2*p[i]+sum(p[j] for j in adj[i]) for i in range(n)]
                d=m
                for v in pts:
                    delta=tuple(a-b for a,b in zip(v,p))
                    k=reduce(gcd,delta,0)
                    if not k or min(delta)<0<max(delta):
                        continue
                    if min(delta)<0:
                        k=-k
                    b=tuple(a//k for a in delta)
                    d+=real(b) and sum(a*z for a,z in zip(b,pair))==k
                assert d==deg[h]
        return dict(w=word+J,L=L,cosets=len(pts),hits=sorted(hits),
                    positive_cosets=len(pos),pos_up=sum(deg[v]>L for v in up),
                    witness=None if z is None else (words[z]+J,deg[z]),
                    eligible=[(words[v]+J,B[v],deg[v]) for v in elig],
                    survivors=len(survivors))

    # Breadth-first so that a time cutoff still leaves completed length layers.
    # A Boolean subword profile for u is obtained by reading its minimum word
    # onto the profile of w0(J); the table uses the left lifting property.
    levels={zero:""}
    tally=Counter()
    best=None
    start=monotonic()
    for L in range(m,limit+1):
        nextlevel={}
        layer=Counter()
        hits_hist=Counter()
        largest=None
        for count,(c,w) in enumerate(levels.items()):
            if count%64==0 and monotonic()-start>seconds:
                print("TIME CUTOFF",J,C,"last complete length",L-1,
                      "completed tally",sorted(tally.items()),flush=True)
                return
            f=initial
            for s in reversed(w):
                f=f[T[S.index(s)]]
            lo=bound(f)
            if lo>limit:
                continue
            asc=[i for i in range(m,n) if act(c,i)[i]>c[i]]
            if asc:
                sat=f
                for i in asc:
                    sat=sat[T[i]]
                if bound(sat)>limit:
                    continue
            elif L>=10 and lo<=L:
                rec=inspect(c,w)
                if rec is not None:
                    mult=orbit(c)
                    status="regular" if rec["witness"] is None else "decisive"
                    layer[(status,rec["survivors"])]+=mult
                    hits_hist[tuple(rec["hits"])]+=mult
                    if largest is None or rec["cosets"]>largest["cosets"]:
                        largest=rec
                    if status=="decisive":
                        if best is None or (rec["survivors"],-rec["pos_up"])<(best["survivors"],-best["pos_up"]):
                            best=rec
                            print("BEST DECISIVE",J,C,rec,flush=True)
                        if not rec["survivors"]:
                            print("COUNTEREXAMPLE",J,C,rec,flush=True)
                            return
            if L<limit:
                for i in range(n):
                    d=act(c,i)
                    if d[i]>c[i]:
                        k=key(d)
                        if k not in nextlevel:
                            nextlevel[k]=(d,S[i]+w)
        tally.update(layer)
        if layer:
            print("LAYER",J,C,L,"by status",sorted(layer.items()),
                  "by contained seed families",sorted(hits_hist.items()),
                  "largest coset interval",largest,flush=True)
        levels=dict(nextlevel.values())
        if not levels:
            break
    print("COMPLETE",J,C,"through",limit,"zero-base tally",sorted(tally.items()),
          "best decisive",best,flush=True)

J,P,Q="01345","30242302","30252302"
extend(J,"2",[("insertion","2"+P[:k]+Q[:r]+P[k:]+J)
              for k in range(9) for r in range(4,9)],seconds=85)
J,P="0134","30a4a30a"
seeds=[("pure replacement" if r==s==t and r!="ab" else "mixed replacement",
        "ab30"+r+"4"+s+"30"+t+J)
       for r,s,t in product(("a","b","ab"),repeat=3)]
seeds += [("block","ab"+P[:k]+"b"+u+"b"+P[k:]+J)
          for k in range(9) for u in [*J,*("".join(p) for p in permutations(J,2))]]
seeds += [("prefix","ab"+P[:i]+"30b4b30b".translate(str.maketrans(J,"".join(p)))[:j]+J)
          for i,j in product(range(5,9),repeat=2) for p in permutations(J)]
extend(J,"ab",seeds,seconds=185)
```
