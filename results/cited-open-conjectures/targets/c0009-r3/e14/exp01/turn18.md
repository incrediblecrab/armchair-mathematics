```python
from itertools import combinations
from collections import Counter
from time import monotonic
import hashlib
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

# Give every diagonal a direction, including red diagonals. If a and b
# have a common blue neighbor on the clockwise open arc a..b, direct
# b->a. A blue perimeter is exactly the obstruction to doing this.
# Every blue triangle is now a directed cycle. In particular the blue
# in- and out-neighborhoods are red cliques, each of size at most nine.
# Propagate these capacities on the small projections as well as K31.
class Q:
    def __init__(self): self.n=1; self.f=[[1]]
    def v(self): self.n+=1; return self.n
    def add(self,*c):
        if 1 not in c:self.f.append([x for x in c if x!=-1])
    def cap(self,l,k):
        if len(l)<=k:return
        if k==1 and len(l)<=15:
            for a,b in combinations(l,2):self.add(-a,-b)
        else:
            cf=CardEnc.atmost(lits=l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,cf.nv);self.f.extend(cf.clauses)

def graph(n):
    q=Q();E=[[0]*n for _ in range(n)];D=[r[:] for r in E];T=[r[:] for r in E]
    for i,j in combinations(range(n),2):
        e=E[i][j]=E[j][i]=q.v()
        u=D[i][j]=q.v();D[j][i]=-u
        for a,b,v in ((i,j,u),(j,i,-u)):
            z=T[a][b]=q.v();q.add(-z,e);q.add(-z,v);q.add(-e,-v,z)
        q.add(-e,T[i][j],T[j][i])
    for i,j,h in combinations(range(n),3):
        q.add(-E[i][j],-E[j][h],D[h][i])
        q.add(-E[i][j],-E[i][h],D[j][h])
        q.add(-E[i][h],-E[j][h],D[i][j])
        for a,b,c in ((i,j,h),(j,i,h),(h,i,j)):
            q.add(-T[a][b],-T[a][c],-E[b][c])
            q.add(-T[b][a],-T[c][a],-E[b][c])
    for i in range(n):
        q.cap([T[i][j] for j in range(n) if i!=j],9)
        q.cap([T[j][i] for j in range(n) if i!=j],9)
    L=R={}
    for h in range(2,11):
        l={};r={}
        for span in range(h-1,n):
            for i in range(n-span):
                j=i+span
                for V,P,old,inner in ((l,R,(i,j-1),(i+1,j)),(r,L,(i+1,j),(i,j-1))):
                    cl=[E[i][j]]
                    if h>2:cl.append(-P[inner])
                    if h<10:
                        v=V[i,j]=q.v();cl.append(v)
                        if old in V:q.add(-V[old],v)
                    q.add(*cl)
        L,R=l,r
    return q,E,D

# Only the 18 not yet checked at degree 18, all with cut t=0.
jobs='''AAAAABABAAABBBBBBB AAAAABAABABABBBBBB AAAAABAABAABBBBBBB
AAAAABAAABABBBBBBB AAAAABAAAABBBBBBBB AAAAAABBAAABBBBBBB
AAAAAABABABABBBBBB AAAAAABABAABBBBBBB AAAAAABAABBABBBBBB
AAAAAABAABABBBBBBB AAAAAABAAABBBBBBBB AAAAAAABBAABBBBBBB
AAAAAAABABBABBBBBB AAAAAAABABABBBBBBB AAAAAAABAABBBBBBBB
AAAAAAAABBABBBBBBB AAAAAAAABABBBBBBBB AAAAAAAAABBBBBBBBB'''.split()
assert len(set(jobs))==18 and all(w.count('A')==w.count('B')==9 for w in jobs)
memo={}
def proj(w,ts):
    k=19;n=k+len(ts)
    if n not in memo:
        q,E,D=graph(n);memo[n]=Minisat22(bootstrap_with=q.f),E,D
    s,E,D=memo[n];order=[]
    for g in range(k+1):
        order.extend(k+j for j,x in enumerate(ts) if x//2==g)
        if g<k:order.append(g)
    p=[order.index(i) for i in range(n)];ass=[]
    for i,j in combinations(range(n),2):
        e,v=E[p[i]][p[j]],D[p[i]][p[j]]
        if i==0:
            ass.append(e if j<k else -e)
            # Every A and B is matched, so its anchor-edge direction
            # is forced by a triangle. For a red anchor diagonal of
            # side 0 the common neighbors occur on 0..j.
            ass.append((v if w[j-1]=='A' else -v) if j<k else (-v if ts[j-k]%2==0 else v))
        elif j<k and (w[i-1]!='A' or w[j-1]!='B'):ass.append(-e)
        elif i<k<=j:
            earlier=(p[i]-p[0])%n<(p[j]-p[0])%n
            if earlier!=(ts[j-k]%2==0):ass.append(-e)
    ok,trail=s.propagate(assumptions=ass)
    if not ok:return None
    vals=set(ass)|set(trail);out={}
    for i,j in combinations(range(n),2):
        for h,v in enumerate((E[p[i]][p[j]],D[p[i]][p[j]])):
            if v in vals:out[h,i,j]=1
            elif -v in vals:out[h,i,j]=-1
    return out

def instance(w):
    q,E,D=graph(31);k=19;m=12
    core=proj(w,[]);one={};cap={}
    if core is None:q.add();return q,E,()
    for x in range(40):
        z=proj(w,[x])
        if z is None:continue
        one[x]=z;lo=1;hi=m+1
        while hi-lo>1:
            h=(lo+hi)//2
            if proj(w,[x]*h) is None:hi=h
            else:lo=h
        cap[x]=lo
    pair={(x,y):proj(w,[x,y]) for x in cap for y in cap if x//2<=y//2}
    def mx(a,b):return min(m,sum(c for x,c in cap.items() if a<=x//2<b))
    if mx(0,k+1)<m:q.add();return q,E,()
    C=[{p:q.v() for p in range(j,j+m+1) if m-mx(j+1,k+1)<=p-j<=mx(0,j+1)} for j in range(k)]
    V=[{} for _ in range(31)]
    for x in cap:
        g=x//2
        for p in range(g,g+m):
            if p-g<mx(0,g+1) and m-1-(p-g)<mx(g,k+1):V[p][x]=q.v()
    for j,c in enumerate(C):
        q.add(*c.values());q.cap(list(c.values()),1)
        if j:
            for p,u in c.items():q.add(-u,*[v for h,v in C[j-1].items() if h<p])
    for p,u in enumerate(V):
        ls=list(u.values())+[c[p] for c in C if p in c]
        q.add(*ls);q.cap(ls,1)
        for x,v in u.items():
            g=x//2
            if g:q.add(-v,*[z for h,z in C[g-1].items() if h<p])
            if g<k:q.add(-v,*[z for h,z in C[g].items() if h>p])
    use={}
    for x,c in cap.items():
        vs=[u[x] for u in V if x in u];q.cap(vs,c);v=use[x]=q.v()
        for u in vs:q.add(-u,v)
        q.add(-v,*vs)
    Z={}
    for h,physical in enumerate((E,D)):
        Y=[[q.v() for _ in range(31)] for _ in range(k)]
        for j,c in enumerate(C):
            for p,u in c.items():
                for a in range(31):
                    if a!=p:
                        v=physical[p][a]
                        q.add(-u,-Y[j][a],v);q.add(-u,Y[j][a],-v)
        for i,j in combinations(range(k),2):
            ij=h,i,j;v=Z[ij]=q.v()
            if ij in core:q.add(core[ij]*v)
            for a,b,sg in ((i,j,1),(j,i,-1 if h else 1)):
                for p,u in C[b].items():
                    q.add(-u,-v,sg*Y[a][p]);q.add(-u,v,-sg*Y[a][p])
            if ij not in core:
                for x,z in one.items():
                    if ij in z:q.add(-use[x],z[ij]*v)
        for p,opts in enumerate(V):
            for x,v in opts.items():
                for i in range(k):
                    sg=one[x].get((h,i,k))
                    if sg:q.add(-v,sg*Y[i][p])
        # Each outsider must hit BOTH nine-cliques in blue. Stronger:
        # the uncovered vertices of either clique together with the
        # outsider are red, independent of all merge choices.
        if not h:
            for p,u in enumerate(V):
                for v in u.values():
                    for c in 'AB':q.add(-v,*[Y[j][p] for j in range(1,k) if w[j-1]==c])
    for x,y in combinations(cap,2):
        zz=[pair[x,y]]
        if x//2==y//2:zz.append(pair[y,x])
        zz=[z for z in zz if z is not None]
        if not zz:q.add(-use[x],-use[y]);continue
        for ij,v in Z.items():
            if ij in core or ij in one[x] or ij in one[y]:continue
            u=zz[0].get(ij)
            if u and all(z.get(ij)==u for z in zz):q.add(-use[x],-use[y],u*v)
    inc=[[] for _ in w]
    for i,j in combinations(range(18),2):
        if w[i]=='A' and w[j]=='B':
            v=q.v();q.add(-v,Z[0,i+1,j+1]);inc[i].append(v);inc[j].append(v)
    for ls in inc:q.add(*ls);q.cap(ls,1)
    # Pairs of outsiders also imply edges to named vertices. Only add
    # pair-only conclusions; singleton consequences are already above.
    for i,j in combinations(range(31),2):
        for x,u in V[i].items():
            for y,v in V[j].items():
                if x//2>y//2:continue
                z=pair[x,y]
                if z is None:q.add(-u,-v);continue
                for h,F in enumerate((E,D)):
                    sg=z.get((h,k,k+1))
                    if sg:q.add(-u,-v,sg*F[i][j])
    return q,E,(len(cap),sum(cap.values()))

def rup(f,pf):
    h=hashlib.sha256();n=0
    with Minisat22(bootstrap_with=f) as ck:
        bottom=ck.get_status() is False
        for line in (pf or [])+['0']:
            if line.startswith('d'):continue
            *c,end=map(int,line.split());assert end==0
            if not bottom:
                ok,_=ck.propagate(assumptions=[-u for u in c]);assert not ok
                bottom=not ck.add_clause(c,no_return=False)
            h.update((line+'\n').encode());n+=1
        assert bottom
    return n,h.hexdigest()

def verify(B):
    import math
    print('BLUE',sorted(B),flush=True)
    red=[[i!=j and (min(i,j),max(i,j)) not in B for j in range(31)] for i in range(31)]
    x=y=0
    for a,b,c,d,e,f,g,h,i,j in combinations(range(31),10):
        if red[a][j]:
            x+=red[b][j] and red[b][i] and red[c][i] and red[c][h] and red[d][h] and red[d][g] and red[e][g] and red[e][f]
            y+=red[a][i] and red[b][i] and red[b][h] and red[c][h] and red[c][g] and red[d][g] and red[d][f] and red[e][f]
    cyc=sum((i,j) in B and (j,k) in B and (k,l) in B and (i,l) in B for i,j,k,l in combinations(range(31),4))
    print('certificate',math.comb(31,10),x,y,math.comb(31,4),cyc,flush=True)
    assert x==y==cyc==0

start=monotonic();done=[]
for w in jobs:
    if monotonic()-start>247:break
    begin=monotonic();q,E,profile=instance(w)
    with Glucose4(bootstrap_with=q.f,with_proof=True) as s:
        s.conf_budget(75000);ans=s.solve_limited()
        if ans is True:
            M=set(s.get_model());verify({(i,j) for i,j in combinations(range(31),2) if E[i][j] in M});break
        if ans is False:
            a,h=rup(q.f,s.get_proof());done.append((w,a,h))
        print(w,ans,'profile',profile,'conflicts',s.accum_stats()['conflicts'],
              'seconds',round(monotonic()-begin,2),flush=True)
print('checked',[w for w,a,h in done],'additions',sum(a for w,a,h in done),
      'aggregate',hashlib.sha256(repr(done).encode()).hexdigest(),
      'open',sorted(set(jobs)-{w for w,a,h in done}),flush=True)
```
