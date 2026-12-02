```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from pysat.solvers import Solver

# Target a possible obstruction invisible in symmetric examples: a
# five-join cut separating two unions of displayed pentagons. Determine
# exactly which boundary color patterns each small shore can realize.
def edge(a,b):
    return min(a,b),max(a,b)

D = list(combinations(range(5),2))
P5 = list(permutations(range(5)))
def canon(p):
    p=tuple(p)
    return min(a[i:]+a[:i] for a in (p,p[::-1]) for i in range(5))
orders=sorted({canon(p) for p in P5})
adj=[{edge(p[i-1],p[i]) for i in range(5)} for p in orders]
identity=tuple(range(5))
relabel=[[D.index(edge(p[i],p[j])) for i,j in D] for p in P5]

# In a Tait coloring a 5-cut has odd multiplicity of each color, hence
# a unique pair of minority ports. For a pentagon that pair must be
# adjacent, and this condition suffices. Verify the local table.
sig=[]
for d,(i,j) in enumerate(D):
    for c,x,y in permutations(range(3)):
        s=[c]*5
        s[i],s[j]=x,y
        sig.append((tuple(s),d))
assert {s for s,d in sig if D[d] in adj[0]}=={
    tuple(3-r[j-1]-r[j] for j in range(5))
    for r in product(range(3),repeat=5) if all(r[j-1]!=r[j] for j in range(5))}

def capped_quotients(h):
    # Contract the complementary shore to a distinguished degree-5
    # vertex h. All quotient cuts have size >=5. No multiplicity can
    # exceed two: isolate the two endpoint blocks. Conversely enumerate
    # all such capped quotients, up to permutations fixing the cap.
    q=h+1
    pairs=list(combinations(range(q),2))
    idx={e:i for i,e in enumerate(pairs)}
    perms=[p+(h,) for p in permutations(range(h))]
    images=[[idx[edge(p[a],p[b])] for a,b in pairs] for p in perms]
    def enum(i,need,prefix):
        if i==q-1:
            if need[i]==0:
                yield prefix
            return
        for row in product(range(3),repeat=q-i-1):
            if sum(row)!=need[i]:
                continue
            rem=tuple(a-b for a,b in zip(need[i+1:],row))
            if all(0<=a<=2*(q-i-2) for a in rem):
                yield from enum(i+1,need[:i+1]+rem,prefix+row)
    seen=set()
    for m in enum(0,(5,)*q,()):
        if m in seen:
            continue
        seen.update(tuple(m[k] for k in im) for im in images)
        if all(sum(x for x,(a,b) in zip(m,pairs) if (a in S)!=(b in S))>=5
               for size in range(1,q//2+1) for S in combinations(range(q),size)):
            yield m

def structure(h,m):
    joins=[(a,b) for (a,b),mab in zip(combinations(range(h+1),2),m)
           for k in range(mab)]
    inc=[[j for j,e in enumerate(joins) if b in e] for b in range(h+1)]
    assert all(len(x)==5 for x in inc)
    return joins,inc

@lru_cache(None)
def rotation_bits(h):
    N=12**h
    allbits=(1<<N)-1
    by=[]
    for b in range(h):
        stride=12**(h-1-b)
        run=(1<<stride)-1
        repeat=allbits//((1<<(12*stride))-1)
        by.append([repeat*sum(run<<(j*stride) for j in range(12) if d in adj[j]) for d in D])
    return allbits,by

def classify(h,m):
    joins,inc=structure(h,m)
    allbits,by=rotation_bits(h)
    elig=allbits
    for a,b in combinations(range(h),2):
        jj=[j for j,e in enumerate(joins) if e==(a,b)]
        if len(jj)==2:
            da,db=(D.index(tuple(inc[v].index(j) for j in jj)) for v in (a,b))
            elig &= ~(by[a][da]&by[b][db])
    # No internal square is permitted. Rounding split pentagons to
    # their majority side cannot increase a cut. Thus, for a completed
    # 5-edge-connected quotient, absence of squares suffices for cyclic
    # connectivity >=5: a disappearing shore of a <=4 cut has <=4 vertices.
    tables=[]
    for b in range(h):
        known=[i for i,j in enumerate(inc[b])
               if joins[j][0]<b or joins[j][1]==h]
        tab=defaultdict(list)
        for s,d in sig:
            tab[tuple(s[i] for i in known)].append((s,by[b][d]))
        tables.append(([inc[b][i] for i in known],tab))
    possible=[]
    color=[-1]*len(joins)
    for x,y in D:
        for i,j in enumerate(inc[h]):
            color[j]=1 if i==x else 2 if i==y else 0
        success=0
        def dfs(b,rot):
            nonlocal success
            if b==h:
                success |= rot
                return
            known,tab=tables[b]
            for s,mask in tab.get(tuple(color[j] for j in known),()):
                z=rot&mask
                if z:
                    for j,c in zip(inc[b],s):
                        color[j]=c
                    dfs(b+1,z)
        dfs(0,elig)
        possible.append(success)
    parts={0:elig}
    for d,valid in enumerate(possible):
        tmp={}
        for mask,bits in parts.items():
            a,b=bits&~valid,bits&valid
            if a:
                tmp[mask]=a
            if b:
                tmp[mask|(1<<d)]=b
        parts=tmp
    assert sum(bits.bit_count() for bits in parts.values())==elig.bit_count()
    return parts

def rotation(h,num):
    return tuple((num//12**(h-1-b))%12 for b in range(h))

data={}
for h in (1,3,5):
    counts=Counter()
    examples={}
    nq=0
    if h==1:
        nq=1
        for t,A in enumerate(adj):
            mask=sum(1<<D.index(d) for d in A)
            counts[mask]+=1
            examples[mask]=((5,), (t,))
    else:
        for m in capped_quotients(h):
            nq+=1
            for mask,bits in classify(h,m).items():
                counts[mask]+=bits.bit_count()
                if mask not in examples:
                    examples[mask]=(m,rotation(h,(bits&-bits).bit_length()-1))
    orbit={}
    for mask,ex in examples.items():
        for p,im in zip(P5,relabel):
            new=sum(1<<im[k] for k in range(10) if mask>>k&1)
            orbit.setdefault(new,(ex,p))
    minimal=sorted(x for x in orbit if not any(x!=y and x&y==y for y in orbit))
    hist=Counter()
    for mask,v in counts.items():
        hist[mask.bit_count()]+=v
    print("shore pentagons",h,"rooted quotient types",nq,"eligible internal rotations",
          sum(counts.values()),"by number of possible minority pairs",dict(sorted(hist.items())),
          "minimal named masks after S5",len(minimal),flush=True)
    data[h]=(orbit,minimal)

def shore(h,ex):
    (m,t),p=ex
    joins,inc=structure(h,m)
    def v(b,j):
        return 5*b+orders[t[b]].index(inc[b].index(j))
    inner=[]
    ports=[-1]*5
    for j,(a,b) in enumerate(joins):
        if b==h:
            ports[p[inc[h].index(j)]]=v(a,j)
        else:
            inner.append(edge(v(a,j),v(b,j)))
    return inner,ports

def rim(q):
    return [edge(5*b+i,5*b+(i+1)%5) for b in range(q) for i in range(5)]

def formula(E,p,weak):
    inc=[set() for _ in range(2*len(E)//3)]
    for i,(u,v) in enumerate(E):
        inc[u].add(i)
        inc[v].add(i)
    line=[(inc[u]|inc[v])-{i} for i,(u,v) in enumerate(E)]
    cnf=[]
    for i,A in enumerate(line):
        row=list(range(1+p*i,1+p*i+p))
        cnf.append(row)
        cnf.extend([-a,-b] for a,b in combinations(row,2))
        for j in A.union(*(line[k] for k in A)):
            if j<i:
                cnf.extend([-1-p*i-c,-1-p*j-c] for c in range(0 if j in A else weak,p))
    return cnf

def solve(E,p,weak):
    with Solver(name='g4',bootstrap_with=formula(E,p,weak)) as sol:
        if not sol.solve():
            return None
        pos={x for x in sol.get_model() if x>0}
    C=[next(c for c in range(p) if 1+p*i+c in pos) for i in range(len(E))]
    for c in range(p):
        F={e for e,a in zip(E,C) if a==c}
        U={v for e in F for v in e}
        assert len(U)==2*len(F)
        if c>=weak:
            assert {e for e in E if e[0] in U and e[1] in U}==F
    return ''.join(map(str,C))

def nosquare(M):
    by=defaultdict(list)
    for u,v in M:
        a,i=divmod(u,5)
        b,j=divmod(v,5)
        z=by[a,b]
        if any((i-x)%5 in (1,4) and (j-y)%5 in (1,4) for x,y in z):
            return False
        z.append((i,j))
    return True

for h in (1,3,5):
    for k in (1,3,5):
        if k<h:
            continue
        A,small=data[h]
        B,tiny=data[k]
        mi=min((x&y).bit_count() for x in small for y in tiny)
        print("shore sizes",h,k,"minimum common minority pairs over ALL port bijections",mi,flush=True)
        # Verify directly on a difficult eligible assembly. Nonempty mask
        # intersection is exactly the gluing criterion: permute the colors
        # on one side to match the majority color and both named minorities.
        witness=False
        for x in small:
            for y in tiny:
                if (x&y).bit_count()!=mi:
                    continue
                L,U=shore(h,A[x])
                H,W=shore(k,B[y])
                M=sorted(L+[(a+5*h,b+5*h) for a,b in H]
                         +[edge(a,b+5*h) for a,b in zip(U,W)])
                if not nosquare(M):
                    continue
                E=rim(h+k)+M
                T=solve(E,3,3)
                assert (T is not None)==bool(x&y)
                C=solve(E,6,2)
                if C is None:
                    print("APPARENT UNRESTRICTED FAILURE; needs independent proof",E,flush=True)
                    raise SystemExit
                print("eligible minimum-overlap witness","masks",hex(x),hex(y),
                      "M",M,"rim_then_sorted_matching",C,flush=True)
                witness=True
                break
            if witness:
                break
        if not witness:
            print("minimum is a lower bound for square-free gluings; stored representatives did not attain it",
                  flush=True)
```
