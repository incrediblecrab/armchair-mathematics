```python
from itertools import combinations
from time import monotonic
import hashlib, math
from pysat.solvers import Minisat22, Glucose4
from pysat.card import CardEnc, EncType

# The remaining degree-18 words all have t=0. Use a central red edge,
# with four steps inward and four outward. Aggregate each extension
# along the two ordered chains instead of generating all nested triples.
jobs = """AAAAABABAAABBBBBBB AAAAABAABABABBBBBB AAAAABAABAABBBBBBB
AAAAABAAABABBBBBBB AAAAABAAAABBBBBBBB AAAAAABBAAABBBBBBB
AAAAAABABABABBBBBB AAAAAABABAABBBBBBB AAAAAABAABBABBBBBB
AAAAAABAABABBBBBBB AAAAAABAAABBBBBBBB AAAAAAABBAABBBBBBB
AAAAAAABABBABBBBBB AAAAAAABABABBBBBBB AAAAAAABAABBBBBBBB
AAAAAAAABBABBBBBBB AAAAAAAABABBBBBBBB AAAAAAAAABBBBBBBBB""".split()
assert len(set(jobs)) == 18

class CNF:
    def __init__(self):
        self.n=1; self.f=[[1]]
    def var(self):
        self.n+=1; return self.n
    def add(self,*c):
        if 1 not in c:self.f.append([x for x in c if x!=-1])
    def cap(self,ls,h):
        h-=ls.count(1);ls=[x for x in ls if abs(x)!=1]
        if h<0:self.add();return
        if len(ls)<=h:return
        if h==1 and len(ls)<=15:
            for a,b in combinations(ls,2):self.add(-a,-b)
        else:
            cf=CardEnc.atmost(lits=ls,bound=h,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,cf.nv);self.f.extend(cf.clauses)

def base(n):
    q=CNF();E=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):E[i][j]=E[j][i]=q.var()
    for i,j,k,l in combinations(range(n),4):q.add(-E[i][j],-E[j][k],-E[k][l],-E[l][i])
    L=R={}
    for h in range(2,11):
        l={};r={}
        for span in range(h-1,n):
            for i in range(n-span):
                j=i+span
                for D,P,prev,inner in ((l,R,(i,j-1),(i+1,j)),(r,L,(i+1,j),(i,j-1))):
                    cl=[E[i][j]]
                    if h>2:cl.append(-P[inner])
                    if h<10:
                        v=D[i,j]=q.var();cl.append(v)
                        if prev in D:q.add(-D[prev],v)
                    q.add(*cl)
        L,R=l,r
    return q,E

cache={}
def project(w,ts):
    k=19;n=k+len(ts)
    if n not in cache:
        q,E=base(n);cache[n]=Minisat22(bootstrap_with=q.f),E
    s,E=cache[n];order=[]
    for g in range(k+1):
        order.extend(k+j for j,x in enumerate(ts) if x//2==g)
        if g<k:order.append(g)
    p=[order.index(i) for i in range(n)];ass=[]
    for i,j in combinations(range(n),2):
        v=E[p[i]][p[j]]
        if i==0:ass.append(v if j<k else -v)
        elif j<k:
            if w[i-1]!='A' or w[j-1]!='B':ass.append(-v)
        elif i<k:
            before=(p[i]-p[0])%n<(p[j]-p[0])%n
            if before!=(ts[j-k]%2==0):ass.append(-v)
    ok,trail=s.propagate(assumptions=ass)
    if not ok:return None
    vals=set(ass)|set(trail)
    return {(i,j):int(E[p[i]][p[j]] in vals)-int(-E[p[i]][p[j]] in vals)
            for i,j in combinations(range(n),2)}

def instance(w):
    n=31;k=19;m=12;q=CNF()
    core=project(w,[]);one={};cap={}
    for x in range(40):
        z=project(w,[x])
        if z is None:continue
        one[x]=z;lo=1;hi=m+1
        while hi-lo>1:
            h=(lo+hi)//2
            if project(w,[x]*h) is None:hi=h
            else:lo=h
        cap[x]=lo
    pair={(x,y):project(w,[x,y]) for x in cap for y in cap if x//2<=y//2}
    def mx(a,b):return sum(c for x,c in cap.items() if a<=x//2<b)
    V=[{x:q.var() for x in cap if mx(0,x//2+1)>j and mx(x//2,20)>m-1-j} for j in range(m)]
    use={}
    for x,c in cap.items():
        ls=[u[x] for u in V if x in u];q.cap(ls,c);v=use[x]=q.var()
        for u in ls:q.add(-u,v)
        q.add(-v,*ls)
    gaps=[]
    for j,u in enumerate(V):
        q.add(*u.values());q.cap(list(u.values()),1)
        row={}
        for g in sorted({x//2 for x in u}):
            vs=[v for x,v in u.items() if x//2==g]
            a=row[g]=vs[0] if len(vs)==1 else q.var()
            if len(vs)>1:
                for v in vs:q.add(-v,a)
                q.add(-a,*vs)
            if j:q.add(-a,*[v for h,v in gaps[-1].items() if h<=g])
        gaps.append(row)
    E=[[0]*n for _ in range(n)]
    def val(s):return 1 if s=={1} else -1 if s=={-1} else q.var()
    for i,j in combinations(range(n),2):
        if j<k:
            v=val({core[i,j]})
            if not core[i,j]:
                for x,z in one.items():
                    if z[i,j]:q.add(-use[x],z[i,j]*v)
                for x,y in combinations(cap,2):
                    if one[x][i,j] or one[y][i,j]:continue
                    zs=[pair[x,y]]
                    if x//2==y//2:zs.append(pair[y,x])
                    signs={z[i,j] for z in zs if z is not None}
                    if len(signs)==1:
                        h=next(iter(signs))
                        if h:q.add(-use[x],-use[y],h*v)
        elif i<k:
            u=V[j-k];v=val({one[x][i,k] for x in u})
            for x,a in u.items():
                if one[x][i,k]:q.add(-a,one[x][i,k]*v)
        else:
            opts=[(x,y,pair[x,y]) for x in V[i-k] for y in V[j-k] if (x,y) in pair]
            v=val({z[k,k+1] for x,y,z in opts if z is not None})
            for x,y,z in opts:
                a,b=V[i-k][x],V[j-k][y]
                if z is None:q.add(-a,-b);continue
                if z[k,k+1]:q.add(-a,-b,z[k,k+1]*v)
                for h in range(k):
                    for l,u,t in ((k,i,x),(k+1,j,y)):
                        if not one[t][h,k] and z[h,l]:q.add(-a,-b,z[h,l]*E[h][u])
        E[i][j]=E[j][i]=v
    inc=[[] for _ in w]
    for i,j in combinations(range(18),2):
        if w[i]=='A' and w[j]=='B':
            e=E[i+1][j+1]
            if e!=-1:
                v=q.var();q.add(-v,e);inc[i].append(v);inc[j].append(v)
    for vs in inc:q.add(*vs);q.cap(vs,1)
    for j in range(k,n):
        for c in 'AB':q.add(*[E[i+1][j] for i,s in enumerate(w) if s==c])
    O=[[0]*n for _ in range(n)]
    for a,b in combinations(range(n),2):
        if a>=k or b<k:v=1
        else:
            row=gaps[b-k];ss={a<g for g in row}
            v=1 if ss=={True} else -1 if ss=={False} else q.var()
            if abs(v)>1:
                for g,u in row.items():q.add(-u,v if a<g else -v)
        O[a][b]=v;O[b][a]=-v
    diag={(i,j):q.var() for i,j in combinations(range(n),2)}
    for i,j,h in combinations(range(n),3):
        for a,b,c in ((i,j,h),(j,i,h),(i,h,j),(h,i,j),(j,h,i),(h,j,i)):
            u,v=O[a][b],O[b][c]
            if -1 in (u,v):continue
            for x,y,z,sg in ((a,c,b,1),(a,b,c,-1),(b,c,a,-1)):
                q.add(-u,-v,-E[x][z],-E[z][y],sg*diag[min(x,y),max(x,y)])
    # Arcs all point forward and contain every actual consecutive pair.
    arcs=[(i,i+1,1) for i in range(n-1) if i!=k-1]
    for j,row in enumerate(gaps):
        for g,u in row.items():
            if g:arcs.append((g-1,k+j,u))
            if g<k:arcs.append((k+j,g,u))
    keys={(b,a,r) for b in range(n) for a in range(n) if b!=a
          for r in (-1,1) if r*O[b][a]!=-1}
    ends=[]
    for outward in (False,True):
        prev=None
        for depth in range(1,5):
            exc={key:q.var() for key in sorted(keys)}
            incl={}
            for key in sorted(keys):
                b,a,r=key
                # A path using a exactly starts with red ba, and its
                # continuation starts at a, going in the other direction.
                inner=1 if depth==1 else prev[a,b,-r]
                red=-E[b][a];ordlit=r*O[b][a]
                if red==-1:incl[key]=exc[key]
                elif red==ordlit==inner==1:incl[key]=1
                else:
                    v=incl[key]=q.var();q.add(-exc[key],v)
                    q.add(-red,-ordlit,-inner,v)
            for u,v,guard in arcs:
                for b in range(n):
                    if b in (u,v):continue
                    for r in (-1,1):
                        a,c=(u,v) if (r==1)!=outward else (v,u)
                        key=b,a,r;dest=b,c,r
                        if key in incl and dest in exc:q.add(-guard,-incl[key],exc[dest])
            prev=exc
        ends.append(prev)
    inside,outside=ends
    for b,a,r in sorted(keys):
        q.add(E[b][a],-r*O[b][a],-inside[a,b,-r],-outside[b,a,r])
    return q,E,V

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

def verify(B,n):
    r=[[i!=j and (min(i,j),max(i,j)) not in B for j in range(n)] for i in range(n)]
    x=y=0
    for a,b,c,d,e,f,g,h,i,j in combinations(range(n),10):
        if r[a][j]:
            x+=r[b][j] and r[b][i] and r[c][i] and r[c][h] and r[d][h] and r[d][g] and r[e][g] and r[e][f]
            y+=r[a][i] and r[b][i] and r[b][h] and r[c][h] and r[c][g] and r[d][g] and r[d][f] and r[e][f]
    cyc=sum((i,j) in B and (j,k) in B and (k,l) in B and (i,l) in B for i,j,k,l in combinations(range(n),4))
    print("literal census",n,len(B),math.comb(n,10),(x,y),math.comb(n,4),cyc,flush=True)
    assert x==y==cyc==0

w0=list(map(int,"100110203334353655666679899898"))
verify({(i,j) for i,j in combinations(range(30),2) if 2<(w0[i]-w0[j])%11<9},30)
start=monotonic();done=[]
for w in jobs:
    if monotonic()-start>235:break
    begin=monotonic();q,E,V=instance(w)
    with Glucose4(bootstrap_with=q.f,with_proof=True) as s:
        s.conf_budget(125000);ans=s.solve_limited()
        if ans is True:
            M=set(s.get_model());ts=[next(x for x,v in u.items() if v in M) for u in V];seq=[]
            for g in range(20):
                seq.extend(19+j for j,x in enumerate(ts) if x//2==g)
                if g<19:seq.append(g)
            B={(i,j) for i,j in combinations(range(31),2) if E[seq[i]][seq[j]] in M}
            print('BLUE',sorted(B),flush=True);verify(B,31);break
        if ans is False:
            a,h=rup(q.f,s.get_proof());done.append((w,a,h))
        print(w,ans,'conflicts',s.accum_stats()['conflicts'],'sec',round(monotonic()-begin,1),flush=True)
print('checked',[w for w,a,h in done],'additions',sum(a for w,a,h in done),
      'aggregate',hashlib.sha256(repr(done).encode()).hexdigest(),
      'open',sorted(set(jobs)-{w for w,a,h in done}),flush=True)
```
