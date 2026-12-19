```python
from collections import Counter
from functools import cache
from time import monotonic

start = monotonic()
I = (1,0,0,1)
S = (-1,0,3,1)
T = (1,1,0,-1)
R = (1,0,-3,-1)
roots = ((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))

def mul(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

def mv(A,x,y):
    a,b,c,d=A
    return a*x+b*y,c*x+d*y

def row(n,A):
    x,y=n
    a,b,c,d=A
    return x*a+y*c,x*b+y*d

M=[I]
for A in M:
    for B in (S,T):
        C=mul(A,B)
        if C not in M:
            M.append(C)
assert len(M)==12
prod=[[M.index(mul(A,B)) for B in M] for A in M]
inv=[r.index(0) for r in prod]
rho=[mv(A,1,1) for A in M]
f=[(int(u<0),int(v<0)) for u,v in rho]
lin=[prod[p][h] for p in range(12) for h in range(12)]
gens=((0,1,M.index(R)),(0,0,M.index(S)),(0,0,M.index(T)))

def right(g,digit):
    x,y,k=g
    a,b,h=gens[digit]
    c,d=mv(M[k],a,b)
    return x+c,y+d,prod[k][h]

def length(g):
    x,y,k=g
    u,v=rho[k]
    return sum(abs((i*(12*x+u)+j*(12*y+v))//12) for i,j in roots)

B=1024
def pack(s,a,b):
    assert 0<=s<144 and 0<=a<B and 0<=b<B
    return (s*B+a)*B+b

def unpack(x):
    t,b=divmod(x,B)
    s,a=divmod(t,B)
    return s,a,b

@cache
def ordinary(x):
    s,a,b=unpack(x)
    p,h=divmod(s,12)
    i,j=f[h]
    X,Y=mv(M[p],a+i,b+j)
    return X,Y,lin[s]

def param(g):
    x,y,k=g
    u,v=rho[k]
    for p in range(12):
        A=M[inv[p]]
        c,d=mv(A,12*x+u,12*y+v)
        if c>0 and d>0:
            a,b=mv(A,x,y)
            h=prod[inv[p]][k]
            i,j=f[h]
            z=pack(12*p+h,a-i,b-j)
            assert ordinary(z)==g
            return z
    raise AssertionError(g)

L=[length(ordinary(pack(s,0,0))) for s in range(144)]
normal={}
for k,(a,b,c,d) in enumerate(M):
    if a*d-b*c==-1:
        n=(a+1,b) if (a+1,b)!=(0,0) else (c,d+1)
        assert row(n,M[k])==n and n!=(0,0)
        normal[k]=n
assert len(normal)==6

def reflected(g,h):
    x,y,k=g
    X,Y,K=h
    n=normal.get(prod[K][inv[k]])
    return n is not None and n[0]*(X-x)+n[1]*(Y-y)==0

def guards(A,B,C,l,m):
    if not A and not B:
        if not C:
            yield l,-1,m,-1
    elif not B:
        if C%A==0 and C//A>=l:
            yield C//A,C//A,m,-1
    elif not A:
        if C%B==0 and C//B>=m:
            yield l,-1,C//B,C//B
    else:
        assert A*B>0
        if A<0:
            A,B,C=-A,-B,-C
        for a in range(l,(C-B*m)//A+1):
            t=C-A*a
            if t%B==0:
                yield a,a,t//B,t//B

D={k:[[] for _ in range(144)] for k in (1,3,5,7)}
for s in range(144):
    p,h=divmod(s,12)
    for t in range(144):
        P,H=divmod(t,12)
        r=prod[lin[t]][inv[lin[s]]]
        if r not in normal:
            continue
        n=normal[r]
        u,v=row(n,M[p])
        U,V=row(n,M[P])
        C0=u*f[h][0]+v*f[h][1]-U*f[H][0]-V*f[H][1]
        for k in D:
            bound=3*((12+k)//2)+1
            gap=L[s]-L[t]-k
            for i in range(-bound,bound+1):
                if (gap-10*i)%6:
                    continue
                j=(gap-10*i)//6
                if abs(j)<=bound:
                    for guard in guards(U-u,V-v,C0-U*i-V*j,max(0,-i),max(0,-j)):
                        D[k][s].append((t,i,j,*guard))

caps=[[(0,0)]*144]
for depth in range(1,9):
    cs=[]
    for s in range(144):
        A=C=0
        for k in D:
            if k<=depth:
                for t,i,j,l,u,m,v in D[k][s]:
                    a,b=caps[depth-k][t]
                    A=max(A,u+1 if u!=-1 else max(l,a-i))
                    C=max(C,v+1 if v!=-1 else max(m,b-j))
        cs.append((A,C))
    caps.append(cs)
regions_count=[sum((a+1)*(b+1) for a,b in cs) for cs in caps]
assert regions_count==[144,972,2098,3527,5193,7108,9276,11732,14476]
print("rule boxes", {k:sum(map(len,D[k])) for k in D}, "regions",regions_count,flush=True)

rules={k:[[((t-s)*B*B+i*B+j,l,u,m,v) for t,i,j,l,u,m,v in rr]
          for s,rr in enumerate(D[k])] for k in D}

@cache
def down(x,k):
    s,a,b=unpack(x)
    out=tuple(x+delta for delta,l,u,m,v in rules[k][s]
              if l<=a and (u==-1 or a<=u) and m<=b and (v==-1 or b<=v))
    assert len(out)==len(set(out))
    return out

def regions(depth):
    for s,(A,C) in enumerate(caps[depth]):
        for a in range(A+1):
            for b in range(C+1):
                yield pack(s,a,b)

def project(x,depth):
    s,a,b=unpack(x)
    A,C=caps[depth][s]
    return pack(s,min(a,A),min(b,C))

def layers(w,depth):
    lev=[{} for _ in range(depth+1)]
    lev[0][w]=0
    for d in range(depth):
        for k in range(1,depth-d+1,2):
            dest=lev[d+k]
            for u in lev[d]:
                for v in down(u,k):
                    dest[v]=dest.get(v,0)+1
    assert all(n>=d for d,rr in enumerate(lev) for n in rr.values())
    return lev

def seeds(lev,children):
    infected=set()
    for d in range(6):
        infected={v for u,n in lev[d].items() if n>d or u in infected
                    for v in children(u,1)}
    marked6={u for u in infected if lev[6][u]==6}
    positive6={u for u,n in lev[6].items() if n>6}
    old_covers={v for u in marked6 for v in children(u,1)}
    old={v for v in old_covers if lev[7][v]==7}
    added={v for u in positive6 for v in children(u,1) if lev[7][v]==7}
    return old,added,marked6,old_covers

stats7=Counter()
seedmap={}
for w in regions(7):
    lev=layers(w,7)
    old,added,m6,oc=seeds(lev,down)
    stats7.update(marked6=len(m6),marked6_regions=bool(m6),
                  old_cover_incidences=sum(len(down(y,1)) for y in m6),
                  old_distinct_starts=len(oc),old=len(old),added=len(added),
                  overlap=len(old&added),new_only=len(added-old),union=len(old|added))
    if old or added:
        seedmap[w]=(old,added)
print("depth 7",dict(stats7),"union regions",len(seedmap),"seconds",round(monotonic()-start,1),flush=True)
assert [stats7[k] for k in ("marked6","marked6_regions","old_cover_incidences",
                            "old_distinct_starts","old")]==[1523,351,8921,6859,1376]

def reduced(x):
    g=ordinary(x)
    n=length(g)
    ds=[]
    while n:
        for i in range(3):
            h=right(g,i)
            if length(h)==n-1:
                g,n=h,n-1
                ds.append(str(i))
                break
        else:
            raise AssertionError(g)
    return ''.join(reversed(ds)) or 'e'

def certificate(w,x,lev,star):
    upper={x}
    z=None
    for d in reversed(range(8)):
        upper={v for v in lev[d] if not upper.isdisjoint(down(v,1))}
        positives=[v for v in upper if lev[d][v]>d]
        if positives:
            z=min(positives)
            break
    assert z is not None
    def cert(v):
        depth=length(ordinary(w))-length(ordinary(v))
        ns=[u for dd in range(depth-1,-1,-2) for u in lev[dd]
            if reflected(ordinary(v),ordinary(u))]
        return reduced(v),length(ordinary(v)),len(ns),len(ns)-depth
    print("WITNESS w",reduced(w),"x",cert(x),"z",cert(z),
          "upward neighbors of x [word,length,upcount,defect]",
          [cert(v) for v in sorted(star)],flush=True)

stats8=Counter()
hist=Counter()
jump_hist=Counter()
candidate_printed=False
for w in regions(8):
    parent=project(w,7)
    if parent not in seedmap:
        continue
    shift=w-parent
    old0,added0=seedmap[parent]
    old={y+shift for y in old0}
    added={y+shift for y in added0}
    lev=layers(w,7)
    assert (old,added)==seeds(lev,down)[:2]
    ys=old|added
    xs={x for y in ys for x in down(y,1)}
    stats8.update(regions=1,old=len(old),added=len(added),overlap=len(old&added),
                  union=len(ys),incidences=sum(len(down(y,1)) for y in ys),
                  starts=len(xs))
    star={x:set() for x in xs}
    upper=[]
    for d in (7,5,3,1):
        for u,n in lev[d].items():
            upper.append((u,ordinary(u),d,n-d))
            for x in down(u,8-d):
                if x in star:
                    star[x].add(u)
    for x,us in star.items():
        g=ordinary(x)
        actual=[(u,d,q) for u,h,d,q in upper if reflected(g,h)]
        assert us=={u for u,d,q in actual} and len(us)>=8
        if len(us)==8:
            det=[8-d for u,d,q in actual if q>0]
            hist[len(det)]+=1
            jump_hist[tuple(sorted(det))]+=1
            if not det and not candidate_printed:
                certificate(w,x,lev,us)
                candidate_printed=True
print("depth 8",dict(stats8),"regular starts by positive-neighbor count",sorted(hist.items()),
      "detector jump multisets",sorted(jump_hist.items()),
      "seconds",round(monotonic()-start,1),flush=True)

# Independent finite test: BFS lengths, intervals by the subword property,
# and all downward reflections by deleting one letter of a fixed reduced word.
balls=[(0,0,0)]
ids={balls[0]:0}
lens=[0]
parents=[None]
for i,g in enumerate(balls):
    if lens[i]==40:
        continue
    for s in range(3):
        h=right(g,s)
        if h not in ids:
            ids[h]=len(balls)
            balls.append(h)
            lens.append(lens[i]+1)
            parents.append((i,s))
assert len(balls)==1969 and list(map(length,balls))==lens
nxt=[[ids.get(right(g,s)) for s in range(3)] for g in balls]
keys=list(map(param,balls))
ideals=[{0}]
deletions=[()]
direct={}
for i in range(len(balls)):
    if i:
        j,s=parents[i]
        ideals.append(ideals[j]|{nxt[z][s] for z in ideals[j]})
        deletions.append((j,)+tuple(nxt[z][s] for z in deletions[j]))
    assert len(set(deletions[i]))==lens[i]
    rr={k:[] for k in D}
    for v in deletions[i]:
        k=lens[i]-lens[v]
        assert k>0 and k%2
        if k in D:
            rr[k].append(keys[v])
    direct[keys[i]]=rr

def dd(u,k):
    return direct[u][k]

finite=Counter()
finite_hist=Counter()
for i,w in enumerate(keys):
    dl=[{} for _ in range(9)]
    for v in ideals[i]:
        d=lens[i]-lens[v]
        if d<=8:
            dl[d][keys[v]]=0
    ups={}
    for d in range(8):
        for u in dl[d]:
            for k in range(1,9-d,2):
                for v in dd(u,k):
                    dl[d+k][v]+=1
                    ups.setdefault(v,[]).append(u)
    rep=project(w,8)
    shift=w-rep
    sl=layers(rep,8)
    for d in range(9):
        assert {u+shift:n for u,n in sl[d].items()}==dl[d],(i,d)
    old,added,m6,oc=seeds(dl,dd)
    parent=project(rep,7)
    shift7=w-parent
    a,b=seedmap.get(parent,(set(),set()))
    assert old=={u+shift7 for u in a} and added=={u+shift7 for u in b}
    xs={v for u in old|added for v in dd(u,1)}
    sy={u+w-parent-shift for u in a|b}
    assert xs=={v+shift for u in sy for v in down(u,1)}
    qs={u:n-d for d,rr in enumerate(dl) for u,n in rr.items()}
    for x in xs:
        us=set(ups[x])
        assert us=={u+shift for d in (7,5,3,1) for u in sl[d]
                    if x-shift in down(u,8-d)}
        if len(us)==8:
            finite_hist[sum(qs[u]>0 for u in us)]+=1
    finite.update(tops=1,pairs6=len(dl[6]),zero6=sum(n==6 for n in dl[6].values()),
                  marked6=len(m6),pairs8=len(dl[8]),zero8=sum(n==8 for n in dl[8].values()),
                  seed7=len(old|added),starts8=len(xs))
assert [finite[k] for k in ("tops","pairs6","zero6","marked6")]==[1969,89763,30831,293]
print("independent direct cross-check through length 40",dict(finite),
      "regular targeted starts by detector count",sorted(finite_hist.items()),
      "seconds",round(monotonic()-start,1),flush=True)
```
