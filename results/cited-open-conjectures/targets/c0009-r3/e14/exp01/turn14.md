```python
from itertools import combinations
from collections import Counter
import hashlib, time, multiprocessing as mp
from pysat.solvers import Minisat22, Glucose4
from pysat.card import CardEnc, EncType

# Check the unverified interior degree-18 cuts. Impose a matching in
# the ACTUAL blue core, not just in the graph of eligible pairs.
class CNF:
    def __init__(self): self.n=0; self.f=[]
    def v(self): self.n+=1; return self.n
    def add(self,*l): self.f.append(list(l))
    def cap(self,l,k):
        if len(l)<=k:return
        if k==1 and len(l)<=16:
            for a,b in combinations(l,2):self.add(-a,-b)
        else:
            c=CardEnc.atmost(lits=l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,c.nv);self.f.extend(c.clauses)

def graph(n,direct):
    q=CNF();E=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):E[i][j]=E[j][i]=q.v()
    if direct:
        for i,j,k,l in combinations(range(n),4):q.add(-E[i][j],-E[j][k],-E[k][l],-E[i][l])
    else:
        for i,j in combinations(range(n),2):
            c=q.v()
            for h in range(n):
                if h not in (i,j):q.add(-E[i][h],-E[j][h],c if i<h<j else -c)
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
                        v=D[i,j]=q.v();cl.append(v)
                        if prev in D:q.add(-D[prev],v)
                    q.add(*cl)
        L,R=l,r
    return q,E

def branchlist():
    W=[]
    for aa in combinations(range(18),9):
        z=['B']*18
        for i in aa:z[i]='A'
        h=0
        for c in z:
            h+=1 if c=='A' else -1
            if h<0:break
        else:W.append(''.join(z))
    assert len(W)==4862
    M=(1<<len(W))-1
    A=[sum(1<<j for j,w in enumerate(W) if w[i]=='A') for i in range(18)]
    out=[]
    for t in range(10):
        o=list(range(18-t,18))+list(range(18-t))
        e=[[M&~(A[min(i,j)]&~A[max(i,j)]) for j in o] for i in o]
        L=R=[[M]*18 for _ in o]
        for h in range(2,11):
            l=[[0]*18 for _ in o];r=[[0]*18 for _ in o]
            for span in range(h-1,18):
                for i in range(18-span):
                    j=i+span
                    l[i][j]=l[i][j-1]|(e[i][j]&R[i+1][j])
                    r[i][j]=r[i+1][j]|(e[i][j]&L[i][j-1])
            L,R=l,r
        v=M
        for i in range(18):v&=~(L[i][-1]|R[0][i])
        for j,w in enumerate(W):
            if (v>>j)&1 and (t!=9 or w<=w[::-1].translate(str.maketrans('AB','BA'))):out.append((w,t))
    assert len(out)==241
    return out

sol={}
def proj(w,t,ts,colors=False):
    k=len(w)+1;n=k+len(ts)
    if n not in sol:
        q,E=graph(n,True);sol[n]=Minisat22(bootstrap_with=q.f),E
    s,E=sol[n]
    seq=[]
    for g in range(k+1):
        seq.extend(k+j for j,x in enumerate(ts) if x//2==g)
        if g<k:seq.append(g)
    p=[seq.index(i) for i in range(n)]
    ass=[]
    for i,j in combinations(range(n),2):
        v=E[p[i]][p[j]]
        if t in (i,j):ass.append(v if j<k else -v)
        elif j<k:
            a,b=sorted(((i-t-1)%k,(j-t-1)%k))
            if w[a]!='A' or w[b]!='B':ass.append(-v)
        elif i<k and (((p[i]-p[t])%n<(p[j]-p[t])%n)!=(ts[j-k]%2==0)):ass.append(-v)
    ok,trail=s.propagate(assumptions=ass)
    if not ok:return None
    if not colors:return True
    z=set(ass)|set(trail)
    return {(i,j):int(E[p[i]][p[j]] in z)-int(-E[p[i]][p[j]] in z) for i,j in combinations(range(n),2)}

def instance(w,t):
    q,E=graph(31,False);d=len(w);k=d+1;m=31-k
    core=proj(w,t,[],True);cap={};one={}
    if core is None:q.add();return q,E
    for x in range(2*(k+1)):
        z=proj(w,t,[x],True)
        if z is None:continue
        one[x]=z;lo=1;hi=m+1
        while hi-lo>1:
            j=(lo+hi)//2
            if proj(w,t,[x]*j) is None:hi=j
            else:lo=j
        cap[x]=lo
    def mx(a,b):return min(m,sum(c for x,c in cap.items() if a<=x//2<b))
    if mx(0,k+1)<m:q.add();return q,E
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
    Y=[[q.v() for _ in range(31)] for j in range(k)]
    for j,c in enumerate(C):
        for p,u in c.items():
            for h in range(31):
                if p!=h:q.add(-u,-Y[j][h],E[p][h]);q.add(-u,Y[j][h],-E[p][h])
    Z={}
    for ij in combinations(range(k),2):
        i,j=ij;e=Z[ij]=q.v()
        if core[ij]:q.add(core[ij]*e)
        for a,b in ((i,j),(j,i)):
            for p,u in C[a].items():q.add(-u,-e,Y[b][p]);q.add(-u,e,-Y[b][p])
        if not core[ij]:
            for x,z in one.items():
                if z[ij]:q.add(-use[x],z[ij]*e)
    for p,u in enumerate(V):
        for x,v in u.items():
            for j in range(k):
                if one[x][j,k]:q.add(-v,one[x][j,k]*Y[j][p])
    for x,y in combinations(cap,2):
        zz=[proj(w,t,[x,y],True)]
        if x//2==y//2:zz.append(proj(w,t,[y,x],True))
        zz=[z for z in zz if z is not None]
        if not zz:q.add(-use[x],-use[y]);continue
        for ij,e in Z.items():
            if core[ij] or one[x][ij] or one[y][ij]:continue
            u=zz[0][ij]
            if u and all(z[ij]==u for z in zz):q.add(-use[x],-use[y],u*e)
    by=[[] for _ in w]
    for i,j in combinations(range(d),2):
        if w[i]=='A' and w[j]=='B':
            a,b=sorted(((t+1+i)%k,(t+1+j)%k))
            v=q.v();by[i].append(v);by[j].append(v);q.add(-v,Z[a,b])
    for vs in by:q.add(*vs);q.cap(vs,1)
    return q,E

def checked(f,proof):
    sha=hashlib.sha256();a=0
    with Minisat22(bootstrap_with=f) as ck:
        bottom=ck.get_status() is False
        for ln in proof+['0']:
            if ln.startswith('d'):continue
            c=list(map(int,ln.split()));assert c.pop()==0
            if not bottom:
                ok,_=ck.propagate(assumptions=[-u for u in c]);assert not ok
                bottom=not ck.add_clause(c,no_return=False)
            sha.update((ln+'\n').encode());a+=1
        assert bottom
    return a,sha.hexdigest()

def job(arg):
    w,t=arg;q,E=instance(w,t)
    with Glucose4(bootstrap_with=q.f,with_proof=True) as s:
        s.conf_budget(180000);ans=s.solve_limited()
        if ans is False:return w,t,*checked(q.f,s.get_proof() or [])
        if ans is None:return w,t,-1,'budget'
        M=set(s.get_model())
        return w,t,-2,[(i,j) for i,j in combinations(range(31),2) if E[i][j] in M]

def certificate(edges):
    B=set(edges);print('BLUE',edges,flush=True)
    red=[[i!=j and (min(i,j),max(i,j)) not in B for j in range(31)] for i in range(31)]
    n0=n1=0
    for a,b,c,d,e,f,g,h,i,j in combinations(range(31),10):
        if red[a][j]:
            n0+=red[b][j] and red[b][i] and red[c][i] and red[c][h] and red[d][h] and red[d][g] and red[e][g] and red[e][f]
            n1+=red[a][i] and red[b][i] and red[b][h] and red[c][h] and red[c][g] and red[d][g] and red[d][f] and red[e][f]
    cyc=sum((i,j) in B and (j,k) in B and (k,l) in B and (i,l) in B for i,j,k,l in combinations(range(31),4))
    print('certificate',n0,n1,cyc,flush=True);assert n0==n1==cyc==0

B=branchlist()
batch=sorted([u for u in B if u[1]<=6],key=lambda u:(-u[1],u[0]))
start=time.monotonic();done=[];unknown=[]
with mp.get_context('fork').Pool(2) as pool:
    it=pool.imap_unordered(job,batch)
    for _ in batch:
        try:w,t,a,h=it.next(timeout=max(.01,265-(time.monotonic()-start)))
        except mp.TimeoutError:break
        if a==-2:certificate(h);break
        if a<0:unknown.append((w,t))
        else:done.append((w,t,a,h))
        if (len(done)+len(unknown))%20==0:print('checked',len(done),'budget',len(unknown),'seconds',round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>265:break
unresolved=sorted(set(batch)-{(w,t) for w,t,a,h in done})
print('CHECKED',sorted(Counter(t for w,t,a,h in done).items()),'additions',sum(a for w,t,a,h in done),
      'aggregate',hashlib.sha256(repr(sorted(done)).encode()).hexdigest(),flush=True)
print('OPEN BY CUT',sorted(Counter(t for w,t in unresolved).items()),'budget',unknown,
      'open index ranges in batch', [i for i,u in enumerate(batch) if u in set(unresolved)],flush=True)
```
