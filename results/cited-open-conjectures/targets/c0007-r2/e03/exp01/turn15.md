```python
from itertools import combinations as C
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer

start=monotonic()
seed=0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0cffddc0
E25=list(C(range(25),2))
seedred={e for j,e in enumerate(E25) if seed>>j&1}
T=10**8
steps=((0,5),(1,5),(1,4),(2,4),(2,3))

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def cliques(a,s,k):
    if k==1:
        for i in bits(s): yield (i,)
        return
    while s.bit_count()>=k:
        z=s&-s;s-=z
        i=z.bit_length()-1
        for q in cliques(a,s&a[i],k-1): yield (i,)+q

def rup(F,proof):
    ct=0
    with Solver(name='m22',bootstrap_with=F) as s:
        for line in proof:
            w=line.split()
            if not w or w[0]=='d':continue
            assert w[-1]=='0'
            q=list(map(int,w[:-1]))
            assert not s.propagate(assumptions=[-x for x in q])[0],(ct,q)
            s.add_clause(q);ct+=1
        assert not s.propagate()[0]
    return ct

# Delete a seed vertex, then change arbitrary edges on the retained 24
# vertices. The replacement maximum-degree pivot has a completely free
# row and insertion gap. Radius counts ONLY changes on those 24 vertices.
def build(drop):
    old=[i for i in range(25) if i!=drop]
    R={}
    nv=0; base=0; F=[]
    def new():
        nonlocal nv
        nv+=1;return nv
    def add(*c):
        if T not in c:F.append([x for x in c if x!=-T])
    for i,j in C(range(24),2):
        x=new()
        if (old[i],old[j]) in seedred:
            R[i,j]=-x
            base|=1<<(x-1)
        else:R[i,j]=x
    for i in range(24):R[i,24]=new()
    def re(i,j):return R[min(i,j),max(i,j)]
    gap=[T]+[new() for j in range(24)]+[-T]
    for j in range(1,24):add(-gap[j+1],gap[j])
    row=[re(i,24) for i in range(24)]
    is17=new()
    def bound(xs,b,lower=False,guard=T):
        nonlocal nv
        if lower:xs,b=[-x for x in xs],len(xs)-b
        if b<0:add(-guard)
        elif b==0:
            for x in xs:add(-guard,-x)
        elif b<len(xs):
            cc=CardEnc.atmost(lits=xs,bound=b,top_id=nv,encoding=EncType.seqcounter)
            nv=cc.nv
            for c in cc.clauses:add(-guard,*c)
    bound(row,17,True);bound(row,18)
    bound(row,17,guard=is17);bound(row,18,True,guard=-is17)
    for i in range(24):
        xs=[re(i,j) for j in range(25) if j!=i]
        with ITotalizer(lits=xs,ubound=18,top_id=nv) as tot:
            nv=tot.top_id;F.extend(tot.cnf.clauses)
            add(-tot.rhs[18]);add(-is17,-tot.rhs[17])
    with ITotalizer(lits=list(range(1,277)),ubound=20,top_id=nv) as tot:
        nv=tot.top_id;F.extend(tot.cnf.clauses)
        thresholds=tot.rhs[:]
    def pathcl(q):
        c=[re(q[i],q[j]) for i,j in steps]
        if 24 in q:
            r=q.index(24)
            if r:c.append(-gap[q[r-1]+1])
            if r<5:c.append(gap[q[r+1]+1])
        return c
    adj=[0]*24
    for i,j in C(range(24),2):
        if re(i,j)<0:
            adj[i]|=1<<j;adj[j]|=1<<i
    for q in cliques(adj,(1<<24)-1,4):
        add(*[-re(i,j) for i,j in C(q+(24,),2)])
    for q in C(range(24),5):
        for r in range(6):
            w=q[:r]+(24,)+q[r:]
            if all(24 in (w[i],w[j]) or re(w[i],w[j])>0 for i,j in steps):
                add(*pathcl(w))
    # Every nonlinear clause added later is a forbidden target, a
    # common-neighbour obstruction, or a proved 12-core density cut.
    return F,R,gap,is17,thresholds,pathcl

def separate(R,gap,is17,model,pathcl):
    pos=set(model)
    g=sum(x in pos for x in gap[1:-1])
    order=list(range(g))+[24]+list(range(g,24))
    rb=[0]*25
    def re(i,j):return R[min(i,j),max(i,j)]
    for (i,j),x in R.items():
        if x in pos:rb[i]|=1<<j;rb[j]|=1<<i
    ds=[r.bit_count() for r in rb]
    assert ds[24]==max(ds)==(17 if is17 in pos else 18)
    cuts=set()
    def cut(c):
        assert T not in c
        t=tuple(sorted(set(x for x in c if x!=-T)))
        assert not any(x in pos for x in t)
        cuts.add(t)
    full=(1<<25)-1
    for q in cliques(rb,full,5):
        cut([-re(i,j) for i,j in C(q,2)])
    blue=[0]*25
    mask=0
    for z,(i,j) in enumerate(E25):
        if rb[order[i]]>>order[j]&1:mask|=1<<z
        else:blue[i]|=1<<j;blue[j]|=1<<i
    paths=0
    for b in range(1,21):
        for e in bits(blue[b]&((1<<24)-(1<<(b+3)))):
            ls=[]
            for f in bits(blue[b]&~((1<<(e+1))-1)):
                ls.extend((a,f) for a in bits(blue[f]&((1<<b)-1)))
            if not ls:continue
            for c in bits(blue[e]&((1<<(e-1))-(1<<(b+1)))):
                for h in bits(blue[c]&((1<<e)-(1<<(c+1)))):
                    for a,f in ls:
                        paths+=1
                        cut(pathcl(tuple(order[v] for v in (a,b,c,h,e,f))))
    for i,j in E25:
        if not rb[i]>>j&1:continue
        X=rb[i]&rb[j]
        if X.bit_count()>12:
            cut([-re(i,j)]+[-re(u,h) for h in list(bits(X))[:13] for u in (i,j)])
        elif X.bit_count()==12:
            # At 12 common neighbours their induced red graph is one of
            # the 301 catalogued triangle-free AP6-avoiders, with <=29 edges.
            q=tuple(bits(X))
            present=[re(u,v) for u,v in C(q,2) if rb[u]>>v&1]
            if len(present)>=30:
                cut([-re(i,j)]+[-re(u,h) for h in q for u in (i,j)]+[-x for x in present[:30]])
        for k in bits(X&~((1<<(j+1))-1)):
            Y=X&rb[k]
            if Y.bit_count()>5:
                cut([-re(i,j),-re(i,k),-re(j,k)]+
                    [-re(u,h) for h in list(bits(Y))[:6] for u in (i,j,k)])
    if not cuts:
        red={e for z,e in enumerate(E25) if mask>>z&1}
        K=sum(all(e in red for e in C(q,2)) for q in C(range(25),5))
        P=sum(not any((q[i],q[j]) in red for i,j in steps) for q in C(range(25),6))
        assert K==P==0
        print("25 CERT",hex(mask),"all 53130 K5 and 177100 AP6 counts",K,P,
              "red edges",len(red),"pivot gap",g,"degrees",[ds[v] for v in order],flush=True)
    return cuts

def run(drop,seconds):
    deadline=monotonic()+seconds
    F,R,gap,selector,th,pathcl=build(drop)
    phases=[-i for i in range(1,277)]
    phases += [R[i,24] if tuple(sorted((j,drop))) in seedred else -R[i,24]
               for i,j in enumerate(v for v in range(25) if v!=drop)]
    phases += [x if j<=drop else -x for j,x in enumerate(gap[1:-1],1)]
    last=-1;results=[];more=[]
    with Solver(name='g4',bootstrap_with=F) as s:
        for radius in (2,4,7,10,15,20,None):
            assumptions=[] if radius is None else [-th[radius]]
            examined=0;status=None
            while monotonic()<deadline:
                s.conf_budget(18000)
                s.set_phases(phases)
                ans=s.solve_limited(assumptions=assumptions)
                if ans is not True:
                    status=ans
                    break
                examined+=1
                cuts=separate(R,gap,selector,s.get_model(),pathcl)
                if not cuts:return True
                for c in sorted(cuts):
                    s.add_clause(c);more.append(c)
            if status is False:
                # The checker uses no learned clauses from the assumption
                # calls. Units encoding the radius are permanent in this replay.
                G=F+more+[[x] for x in assumptions]
                with Solver(name='g4',bootstrap_with=G,with_proof=True) as ss:
                    ss.conf_budget(60000)
                    replay=ss.solve_limited()
                    if replay is False:
                        ct=rup(G,ss.get_proof())
                        last=radius
                        results.append((radius,'checked',examined,ct))
                    else:results.append((radius,'replay incomplete',examined))
            else:results.append((radius,'incomplete',examined))
            if monotonic()>=deadline:break
    print("deleted seed vertex",drop,"greatest checked core radius",last,
          "radius/status/models/RUP",results,"separated clauses",len(more),
          "elapsed",round(monotonic()-start,1),flush=True)
    return False

# Distinct positions even when two deletions yield the same ordered mask.
for drop in (4,0,2,14,10,5,17,3,21,6):
    if monotonic()-start>240:break
    if run(drop,min(30,249-(monotonic()-start))):break
```
