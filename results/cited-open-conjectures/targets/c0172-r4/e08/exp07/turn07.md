```python
import itertools as it
from collections import Counter
from functools import lru_cache
import time
import networkx as nx

L=nx.from_graph6_bytes(b"QhfBKWFAWD`B?bA@b?GCFK_Nw??")
ok,E=nx.check_planarity(L)
assert ok and len(L)==18
seen=set()
ori=[tuple(E.traverse_face(a,b,seen)) for a in E for b in E[a] if (a,b) not in seen]
F=tuple(sorted(tuple(sorted(f)) for f in ori))
f=next(f for f in ori if tuple(sorted(f))==F[0])
if f[(f.index(min(f))+1)%3]!=F[0][1]: ori=[f[::-1] for f in ori]
turn={(f[i],f[(i+1)%3]):(f[(i+2)%3],F.index(tuple(sorted(f)))) for f in ori for i in range(3)}

def slit(p):
    fs=list(map(list,F))
    for i,(a,v,b) in enumerate(zip(p,p[1:],p[2:])):
        q=a
        while q!=b:
            q,j=turn[v,q]
            fs[j][F[j].index(v)]=18+i
    return tuple(tuple(sorted(f)) for f in fs)

def neighborhoods(fs):
    n=max(max(f) for f in fs)+1
    N=[set() for _ in range(n)]
    for f in fs:
        for a,b in it.combinations(f,2):
            N[a].add(b)
            N[b].add(a)
    assert all(N)
    return list(map(sorted,N))

def full_census(fs,U0,expected):
    N=neighborhoods(fs)
    n=len(N)
    M=[f for f in fs if set(f).isdisjoint(U0)]
    touched={v for f in M for v in f}
    U=set(range(n))-touched
    # Direct four-color enumeration, normalized on one required rainbow face.
    A=[set() for _ in N]
    extra=[]
    for h in M+[tuple(N[v]) for v in U if len(N[v]) in (2,3)]:
        for a,b in it.combinations(h,2):
            A[a].add(b); A[b].add(a)
    for v in U:
        if len(N[v])>3: extra.append(N[v])
    order=list(M[0])
    todo=set(range(n))-set(order)
    while todo:
        v=max(todo,key=lambda v:(len(A[v]-todo),len(A[v]&todo),
                                  sum(v in h for h in extra),-v))
        order.append(v); todo.remove(v)
    earlier=[[w for w in A[v] if order.index(w)<i] for i,v in enumerate(order)]
    check=[[] for v in N]
    for h in extra: check[max(order.index(v) for v in h)].append(h)
    bit=[0]*n
    hist=Counter()
    common=proper=0
    sample=None
    def visit(i):
        nonlocal common,proper,sample
        if i==n:
            palettes=[]
            for nb in N:
                z=0
                for w in nb: z|=bit[w]
                palettes.append(z)
            assert all(palettes[v].bit_count()>=min(3,len(N[v])) for v in U)
            D=sum(1<<v for v in touched if palettes[v].bit_count()<3)
            assert all(palettes[v].bit_count()==2 for v in touched if D>>v&1)
            hist[D]+=1
            common+=all(z.bit_count()>=min(3,len(nb)) for z,nb in zip(palettes,N))
            proper+=all(not (z&b) for z,b in zip(palettes,bit))
            if sample is None:
                sample=(bit.copy(),palettes,D)
            return
        v=order[i]
        options=(1<<i) if i<3 else 15
        for w in earlier[i]: options&=~bit[w]
        while options:
            t=options&-options; options-=t; bit[v]=t
            for h in check[i]:
                z=0
                for w in h: z|=bit[w]
                if z.bit_count()<3: break
            else: visit(i+1)
        bit[v]=0
    visit(0)
    normalized=sum(hist.values())
    assert normalized*6==expected and sample is not None
    fm=[sum(1<<v for v in f) for f in M]
    # If selected deficient corners all fail, center choices on a face
    # with j selected corners are 4,2,1,0 for j=0,1,2,3 respectively.
    @lru_cache(None)
    def intersection(S):
        out=1
        for m in fm:
            out*=(4,2,1,0)[(S&m).bit_count()]
            if not out: break
        return out
    def center_ways(D):
        S=D
        total=0
        while True:
            x=intersection(S)
            total+=-x if S.bit_count()%2 else x
            if not S: break
            S=(S-1)&D
        assert total>=1
        return total
    full=24*sum(multiplicity*center_ways(D) for D,multiplicity in hist.items())
    # Independently check the center count for a fixed explicit core word
    # by transferring satisfied-vertex masks, without inclusion-exclusion.
    bits,pal,D=sample
    dp={0:1}
    for f in M:
        trans=[sum(1<<v for v in f if (D>>v)&1 and not pal[v]&col) for col in (1,2,4,8)]
        nxt=Counter()
        for mask,num in dp.items():
            for s in trans: nxt[mask|s]+=num
        dp=nxt
    assert dp[D]==center_ways(D)
    word=''.join(str(b.bit_length()-1) for b in bits)
    c=bits+[(15^bits[a]^bits[b]^bits[d]) for a,b,d in M]
    expanded=[set(nb) for nb in N]+[set(f) for f in M]
    for j,f in enumerate(M,n):
        for v in f: expanded[v].add(j)
    assert all(len({c[w] for w in nb})>=min(3,len(nb)) for nb in expanded)
    return dict(n_core=n,n_expanded=n+len(M),untouched=sorted(U),marks=len(M),
                core_labeled=24*normalized,proper_core_labeled=24*proper,
                common_to_all_submarkings_core_labeled=24*common,
                full_graph_labeled=full,word=word,center_assignments_for_word=dp[D])

start=time.monotonic()
strip=((0,1,5),(0,1,17),(0,4,17),(0,4,7),(4,7,9),(7,8,9))
fs=tuple(f for f in F if f not in strip)
U0={v for v,nb in enumerate(neighborhoods(fs)) if len(nb)<=3}
print("ear strip",strip,full_census(fs,U0,4896),flush=True)
cases=[((0,1,6,8,10,11,4),{1,6,10,11},147840),
       ((0,1,6,16,15,13,4),{18,19,21,22},378624),
       ((0,7,8,6,16,3,4),{18,19,21,22},378624),
       ((0,7,8,6,16,3,17),{18,19,21,22},149760)]
for p,U,cnt in cases:
    fs=slit(p)
    ans=full_census(fs,U,cnt)
    assert ans["proper_core_labeled"]==0
    print("path",p,ans,"elapsed",round(time.monotonic()-start,2),flush=True)
    if p==cases[0][0]:
        print("first path split faces (old face -> new face)",
              [(f,h) for f,h in zip(F,fs) if f!=h],flush=True)
```
