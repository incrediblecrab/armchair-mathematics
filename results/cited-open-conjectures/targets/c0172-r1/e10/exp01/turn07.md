```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter, defaultdict
from random import Random
from time import monotonic
from pysat.solvers import Solver

# Can an arbitrary exterior network of centered faces force a conflict in
# the pair? Test the joint relation on ALL touched rim vertices at once.
# A sufficient universal certificate is a planar virtual cap on those
# vertices whose entire proper boundary relation is in the joint table.
# Place the cap in the hole of any exterior network and apply the 4CT.
rng=Random(170104)
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(vs): return sum(1<<v for v in vs)
def mesh(w,h):
    F=[]
    for y in range(h-1):
        for x in range(w-1):
            a=y*w+x;b,c,d=a+1,a+w+1,a+w
            F+= [(a,b,c),(a,c,d)] if rng.randrange(2) else [(a,b,d),(b,c,d)]
    return F
def ann(r,k):
    while True:
        t=[0]*r
        for _ in range(k):t[rng.randrange(r)]+=1
        if max(t)<k:break
    j=0;F=[]
    for i,x in enumerate(t):
        for _ in range(x):
            F.append((i,r+j,r+(j+1)%k));j=(j+1)%k
        F.append((i,(i+1)%r,r+j))
    if rng.randrange(2):
        F.extend((r+i,r+(i+1)%k,r+k) for i in range(k))
    else:
        p=list(range(r,r+k))
        while len(p)>3:
            j=rng.randrange(len(p));F.append((p[j-1],p[j],p[(j+1)%len(p)]));p.pop(j)
        F.append(tuple(p))
    return F
def structure(F):
    n=1+max(map(max,F))
    es=Counter(tuple(sorted(e)) for f in F for e in combinations(f,2))
    if set(es.values())!={1,2} or n-len(es)+len(F)!=1:return None
    N=[0]*n;rm=defaultdict(list)
    for (a,b),c in es.items():
        N[a]|=1<<b;N[b]|=1<<a
        if c==1:rm[a].append(b);rm[b].append(a)
    if not rm or any(len(z)!=2 for z in rm.values()):return None
    rim=[min(rm)];prev=-1
    while True:
        z=next(w for w in rm[rim[-1]] if w!=prev)
        if z==rim[0]:break
        if z in rim:return None
        prev=rim[-1];rim.append(z)
    if len(rim)!=len(rm):return None
    # In addition to Euler/count tests, check each vertex link is a single
    # path or cycle; this is also used to validate an actual exterior filling.
    for v in range(n):
        link=defaultdict(set)
        for f in F:
            if v in f:
                a,b=(w for w in f if w!=v)
                link[a].add(b);link[b].add(a)
        if not link:return None
        ds=sorted(map(len,link.values()))
        if ds != sorted(([1,1]+[2]*(len(link)-2)) if v in rm else [2]*len(link)):return None
        reached=set();stack=[next(iter(link))]
        while stack:
            w=stack.pop()
            if w not in reached:reached.add(w);stack.extend(link[w]-reached)
        if reached!=set(link):return None
    return n,N,rim,[mask(f) for f in F]

@lru_cache(None)
def rgs(k):
    if not k:return [()]
    return [p+(c,) for p in rgs(k-1) for c in range(min(3,max(p,default=-1)+1)+1)]
@lru_cache(None)
def dis(p):
    if len(p)==2:return ((),)
    out=[]
    for size in range(1,len(p)-1):
        for mid in combinations(range(1,len(p)-1),size):
            ix=(0,)+mid+(len(p)-1,)
            root=tuple(p[i] for i in ix)
            for children in product(*(dis(p[a:b+1]) for a,b in zip(ix,ix[1:]))):
                out.append((root,)+sum(children,()))
    return out
@lru_cache(None)
def caps(k):
    if k<=2:
        w=tuple(range(k))
        return [w],[(1,())]
    ws=[w for w in rgs(k) if all(w[i]!=w[i-1] for i in range(k))]
    face={}
    def relation(q):
        if q not in face:
            face[q]=sum(1<<i for i,w in enumerate(ws)
                        if all(w[x]!=w[q[j-1]] for j,x in enumerate(q))
                        and len({w[x] for x in q})<=3)
        return face[q]
    out={}
    for reg in dis(tuple(range(k))):
        code=(1<<len(ws))-1
        for q in reg:code &= relation(q)
        assert code
        out.setdefault(code,reg)
    return ws,sorted(out.items(),key=lambda z:(z[0].bit_count(),len(z[1]),z[1]))

def lit(v,c):return 4*v+c+1
def variables(n):
    for v in range(n):
        yield [lit(v,c) for c in range(4)]
        for c,d in combinations(range(4),2):yield [-lit(v,c),-lit(v,d)]
def demand(S):
    S=list(S)
    if S:
        for bad in combinations(range(4),min(3,len(S))-1):
            yield [lit(v,c) for v in S for c in range(4) if c not in bad]
def original(F,U):
    n,N,rim,fm=structure(F)
    M=[i for i,f in enumerate(fm) if not f&U]
    adj=[set(bits(s)) for s in N]
    for i in M:
        x=len(adj);adj.append(set(F[i]))
        for v in F[i]:adj[v].add(x)
    with Solver(name='m22',bootstrap_with=variables(len(adj))) as sol:
        for S in adj:
            for cl in demand(S):sol.add_clause(cl)
        if not sol.solve():return False,M,None
        model=set(sol.get_model())
        colors=[next(c for c in range(4) if lit(v,c) in model) for v in range(len(adj))]
        assert all(len({colors[w] for w in S})>=min(3,len(S)) for S in adj)
        return True,M,''.join(map(str,colors))

def instances(data,explicit=None):
    n,N,rim,fm=data;full=(1<<n)-1;R=mask(rim)
    re=[mask((v,rim[i-1])) for i,v in enumerate(rim)]
    z=[]
    for u in (range(1,full) if explicit is None else [explicit]):
        rr=u&R
        if not rr or not any(rr&e==e for e in re) or (R&~rr).bit_count()>8:continue
        if explicit is None and u.bit_count()>12:continue
        def component(bit):
            s=0;front=bit;p=0
            while front:
                b=front&-front
                s|=b;p|=N[b.bit_length()-1];front=u&p&~s
            return s,p&~s
        a,p=component(u&-u);b=u^a
        if not b:continue
        bb,q=component(b&-b)
        if b!=bb or (explicit is None and max(a.bit_count(),b.bit_count())>7):continue
        sh=(p&q).bit_count()
        if sh<2:continue
        M=[i for i,f in enumerate(fm) if not u&f]
        T=0
        for i in M:T|=fm[i]
        if T!=full^u:continue
        P=tuple(v for v in rim if not u>>v&1)
        z.append((u,a,b,M,P,sh))
    rng.shuffle(z)
    z.sort(key=lambda t:(-t[5],-min(len(t[4]),6)))
    return z

# When a virtual cap actually excludes every joint row, try to build the
# exterior. Leave one nonempty gap as the outer face, fan-triangulate the
# others in both orientations, and retest actual (possibly enlarged) demands.
def realize(F,dt,u,P,reg):
    n,N,rim,fm=dt;k=len(P)
    if k<3:return 0
    outside=[];new=n
    for q in reg:
        ps=[P[i] for i in q]
        if len(ps)==3:outside.append(tuple(ps))
        else:
            outside.extend((ps[i-1],v,new) for i,v in enumerate(ps));new+=1
    gaps=[]
    for i,v in enumerate(P):
        j=rim.index(v);w=P[(i+1)%k];g=[v]
        while g[-1]!=w:
            j=(j+1)%len(rim);g.append(rim[j])
        if len(g)>2:gaps.append(g)
    count=0
    for hole in range(len(gaps)):
        rest=[g for j,g in enumerate(gaps) if j!=hole]
        for orient in product((False,True),repeat=len(rest)):
            G=list(F)+outside
            for g,rev in zip(rest,orient):
                t=g[::-1] if rev else g
                G.extend((t[0],t[i],t[i+1]) for i in range(1,len(t)-1))
            if len(set(tuple(sorted(f)) for f in G))!=len(G):continue
            dr=structure(G)
            if not dr:continue
            nn,NN,rr,ff=dr
            if set(rr)!=set(gaps[hole]):continue
            hit=set(v for f,word in zip(G,ff) if not word&u for v in f)
            if hit!=set(range(nn))-set(bits(u)):continue
            count+=1
            ok,M,w=original(G,u)
            if not ok:
                print("COUNTEREXAMPLE faces",G,"center_indices",M,"untouched",list(bits(u)),
                      "independent_original_SAT",ok,flush=True)
                raise SystemExit
    return count

def check(F,dt,z,tag,st,recs):
    u,a,b,M,P,sh=z;n,N,rim,fm=dt
    ws,cap=caps(len(P))
    with Solver(name='g3',bootstrap_with=variables(n)) as s:
        for v,w in {tuple(sorted(e)) for i in M for e in combinations(F[i],2)}:
            for c in range(4):s.add_clause([-lit(v,c),-lit(w,c)])
        for v in bits(u):
            for cl in demand(bits(N[v])):s.add_clause(cl)
        if not s.solve():
            print('EMPTY base_faces',F,'center_indices',M,'U',list(bits(u)),
                  'independent_original',original(F,u),flush=True);raise SystemExit
        pos=neg=0
        def test(i):
            return s.solve(assumptions=[lit(v,c) for v,c in zip(P,ws[i])])
        for code,reg in cap:
            if code&neg:continue
            for j in bits(code&~pos):
                if test(j):pos|=1<<j
                else:neg|=1<<j;break
            else:
                st['universal']+=1
                st['certified_cap_rows']+=code.bit_count()
                st['largest_cap_table']=max(st['largest_cap_table'],code.bit_count())
                if all(N[v].bit_count()>=3 for v in bits(u&mask(rim))):
                    st['universal_no_low_rim']+=1
                st['calls']+=(neg|pos).bit_count()
                return
        st['no_single_cap']+=1
        for j in bits(((1<<len(ws))-1)&~(neg|pos)):
            if test(j):pos|=1<<j
            else:neg|=1<<j
        st['calls']+=(neg|pos).bit_count()
        eliminated=[r for c,r in cap if not c&pos]
        st['disjoint_caps']+=len(eliminated)
        tried=sum(realize(F,dt,u,P,r) for r in eliminated)
        st['actual_fillings_of_disjoint_caps']+=tried
        if 'least' not in recs or pos.bit_count()*recs['least'][1]<len(ws)*recs['least'][0]:
            recs['least']=(pos.bit_count(),len(ws),dict(tag=tag,F=F,M=M,A=list(bits(a)),B=list(bits(b)),
                    touched_rim=P,joint_cycle_words=[ws[j] for j in bits(pos)],disjoint_caps=len(eliminated),
                    original=original(F,u)))
        # Stronger universal test. The exterior's proper colorings hit
        # every virtual cap, including ones whose faces are themselves
        # replaced by independently chosen cones. A single cap is enough
        # iff its whole relation lies in the joint table, so its failure
        # here is inconclusive, not an obstruction certificate.

small=[(0,1,7),(0,3,4),(0,4,5),(0,5,6),(0,6,8),(0,7,8),(1,2,7),(2,7,9),
       (2,9,10),(3,4,5),(3,5,12),(3,10,12),(5,6,8),(5,8,10),(5,10,12),
       (7,8,9),(8,9,11),(8,10,11),(9,10,11)]
disks=[('pin16',small,mask((0,1,6,10,11,12)))]
for j in range(8):
    for w,h in ((4,4),(5,3),(4,3)):
        disks.append(('mesh',mesh(w,h),None))
    for r,k in ((6,4),(7,5),(8,6),(9,5),(8,7)):
        disks.append(('ann',ann(r,k),None))
start=monotonic();by=defaultdict(Counter);recs={};hist=Counter()
for di,(tag,F,explicit) in enumerate(disks):
    if monotonic()-start>190:break
    dt=structure(F);assert dt
    data=instances(dt,explicit);st=by[tag];st['disks']+=1;st['eligible']+=len(data)
    for z in data[:200]:
        check(F,dt,z,(tag,di),st,recs);st['tested']+=1;hist[len(z[4])]+=1
print('FAMILY',dict((g,dict(c)) for g,c in by.items()),'TOUCHED_RIM_HIST',dict(hist))
if recs:print('LEAST',recs['least'])
```
