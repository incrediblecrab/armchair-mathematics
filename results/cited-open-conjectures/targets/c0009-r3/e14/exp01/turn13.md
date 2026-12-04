```python
from itertools import combinations
from collections import Counter
from time import monotonic
import base64, hashlib, json, zlib

src = r'''
from itertools import combinations
from pysat.solvers import Minisat22, Glucose4
from pysat.card import CardEnc, EncType
from collections import Counter
import hashlib, time

class Q:
    def __init__(self): self.n=0; self.f=[]
    def var(self): self.n+=1; return self.n
    def add(self,*l): self.f.append(list(l))
    def cap(self,l,k):
        if len(l)<=k:return
        if k==1 and len(l)<=16:
            for a,b in combinations(l,2): self.add(-a,-b)
        else:
            c=CardEnc.atmost(lits=l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,c.nv);self.f.extend(c.clauses)

def graph(n,direct=False):
    q=Q();E=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):E[i][j]=E[j][i]=q.var()
    if direct:
        for i,j,k,l in combinations(range(n),4):q.add(-E[i][j],-E[j][k],-E[k][l],-E[l][i])
    else:
        for i,j in combinations(range(n),2):
            c=q.var()
            for k in range(n):
                if k not in (i,j):q.add(-E[i][k],-E[k][j],c if i<k<j else -c)
    L=R={}
    for h in range(2,11):
        l={};r={}
        for span in range(h-1,n):
            for i in range(n-span):
                j=i+span
                for D,P,old,inner in ((l,R,(i,j-1),(i+1,j)),(r,L,(i+1,j),(i,j-1))):
                    cl=[E[i][j]]
                    if h>2:cl.append(-P[inner])
                    if h<10:
                        u=D[i,j]=q.var();cl.append(u)
                        if old in D:q.add(-D[old],u)
                    q.add(*cl)
        L,R=l,r
    return q,E

def branches():
    for a,b in ((8,9),(9,8),(9,9)):
        d=a+b;W=[]
        for A0 in combinations(range(d),a):
            w=['B']*d
            for i in A0:w[i]='A'
            f=h=0
            for c in w:
                if c=='A':f+=1
                elif f:f-=1;h+=1
            if h==min(a,b):W.append(''.join(w))
        assert len(W)==4862
        M=(1<<len(W))-1
        A=[sum(1<<j for j,w in enumerate(W) if w[i]=='A') for i in range(d)]
        for t in range(11 if d==17 else 10):
            o=list(range(d-t,d))+list(range(d-t))
            e=[[M&~(A[min(i,j)]&~A[max(i,j)]) for j in o] for i in o]
            L=R=[[M]*d for _ in o]
            for h in range(2,11):
                l=[[0]*d for _ in o];r=[[0]*d for _ in o]
                for s in range(h-1,d):
                    for i in range(d-s):
                        j=i+s
                        l[i][j]=l[i][j-1]|(e[i][j]&R[i+1][j])
                        r[i][j]=r[i+1][j]|(e[i][j]&L[i][j-1])
                L,R=l,r
            v=M
            for i in range(d):v&=~(L[i][-1]|R[0][i])
            while v:
                x=v&-v;v-=x;w=W[x.bit_length()-1]
                if d!=18 or t!=9 or w<=w[::-1].translate(str.maketrans('AB','BA')):yield w,t

projs={}
def project(w,t,types,colors=False):
    k=len(w)+1;n=k+len(types)
    if n not in projs:
        q,E=graph(n,True);projs[n]=(Minisat22(bootstrap_with=q.f),E)
    s,E=projs[n]
    seq=[]
    for g in range(k+1):
        seq.extend(k+j for j,x in enumerate(types) if x//2==g)
        if g<k:seq.append(g)
    pos=[seq.index(i) for i in range(n)]
    ass=[]
    for x,y in combinations(range(n),2):
        v=E[pos[x]][pos[y]]
        if t in (x,y):ass.append(v if y<k else -v)
        elif y<k:
            a,b=sorted(((x-t-1)%k,(y-t-1)%k))
            if w[a]!='A' or w[b]!='B':ass.append(-v)
        elif x<k:
            if (((pos[x]-pos[t])%n<(pos[y]-pos[t])%n)!=(types[y-k]%2==0)):ass.append(-v)
    ok,trail=s.propagate(assumptions=ass)
    if not ok:return None
    if not colors:return True
    lits=set(trail)|set(ass)
    return {(i,j):int(E[pos[i]][pos[j]] in lits)-int(-E[pos[i]][pos[j]] in lits)
            for i,j in combinations(range(n),2)}

def extend(q,E,w,t):
    n=31;d=len(w);k=d+1;m=n-k
    core=project(w,t,[],True)
    if core is None:q.add();return
    one={};cap={}
    for x in range(2*(k+1)):
        lim=min(m,10-t) if d==17 and x//2<=t else m
        if not lim:continue
        z=project(w,t,[x],True)
        if z is None:continue
        one[x]=z;lo=1;hi=lim+1
        while hi-lo>1:
            h=(lo+hi)//2
            if project(w,t,[x]*h) is None:hi=h
            else:lo=h
        cap[x]=lo
    def mx(a,b):
        bef=sum(c for x,c in cap.items() if a<=x//2<b and x//2<=t)
        aft=sum(c for x,c in cap.items() if a<=x//2<b and x//2>t)
        return min(m,aft+(min(bef,10-t) if d==17 else bef))
    if mx(0,k+1)<m:q.add();return
    C=[{p:q.var() for p in range(j,j+m+1) if m-mx(j+1,k+1)<=p-j<=mx(0,j+1)} for j in range(k)]
    V=[{} for _ in range(n)]
    for x in cap:
        g=x//2
        for p in range(g,g+m):
            if p-g<mx(0,g+1) and m-1-(p-g)<mx(g,k+1):V[p][x]=q.var()
    for j in range(k):
        q.add(*C[j].values());q.cap(list(C[j].values()),1)
        if j:
            for p,u in C[j].items():q.add(-u,*[v for h,v in C[j-1].items() if h<p])
    for p in range(n):
        opts=list(V[p].values())+[s[p] for s in C if p in s]
        q.add(*opts);q.cap(opts,1)
        for x,u in V[p].items():
            g=x//2
            if g:q.add(-u,*[v for h,v in C[g-1].items() if h<p])
            if g<k:q.add(-u,*[v for h,v in C[g].items() if h>p])
    use={}
    for x,c in cap.items():
        vs=[u[x] for u in V if x in u];q.cap(vs,c);use[x]=q.var()
        for v in vs:q.add(-v,use[x])
        q.add(-use[x],*vs)
    Y=[[q.var() for _ in range(n)] for _ in range(k)]
    for j in range(k):
        for p,u in C[j].items():
            for h in range(n):
                if p!=h:
                    q.add(-u,-Y[j][h],E[p][h]);q.add(-u,Y[j][h],-E[p][h])
    Z={}
    for i,j in combinations(range(k),2):
        e=Z[i,j]=q.var();s=core[i,j]
        if s:q.add(s*e)
        for a,b in ((i,j),(j,i)):
            for p,u in C[a].items():q.add(-u,-e,Y[b][p]);q.add(-u,e,-Y[b][p])
        if not s:
            for x,z in one.items():
                if z[i,j]:q.add(-use[x],z[i,j]*e)
    for p,u in enumerate(V):
        for x,v in u.items():
            for j in range(k):
                if one[x][j,k]:q.add(-v,one[x][j,k]*Y[j][p])
    for x,y in combinations(cap,2):
        zz=[project(w,t,[x,y],True)]
        if x//2==y//2:zz.append(project(w,t,[y,x],True))
        zz=[z for z in zz if z is not None]
        if not zz:q.add(-use[x],-use[y]);continue
        for ij,e in Z.items():
            if core[ij] or one[x][ij] or one[y][ij]:continue
            u=zz[0][ij]
            if u and all(z[ij]==u for z in zz):q.add(-use[x],-use[y],u*e)

def check(f,pf):
    digest=hashlib.sha256();nadd=0
    with Minisat22(bootstrap_with=f) as ck:
        bottom=ck.get_status() is False
        for line in list(pf)+['0']:
            if line.startswith('d'):continue
            c=list(map(int,line.split()));assert c.pop()==0
            if not bottom:
                ok,_=ck.propagate(assumptions=[-u for u in c])
                assert not ok,('non-RUP',nadd,c)
                if not ck.add_clause(c,no_return=False):bottom=True
            digest.update((' '.join(map(str,c))+' 0\n').encode());nadd+=1
        assert bottom
    return nadd,digest.hexdigest()

def verify_model(M,E):
    B={(i,j) for i,j in combinations(range(31),2) if E[i][j] in M}
    print('BLUE',sorted(B),flush=True)
    red=[[i!=j and (min(i,j),max(i,j)) not in B for j in range(31)] for i in range(31)]
    c0=c1=0
    for a,b,c,d,e,f,g,h,i,j in combinations(range(31),10):
        if red[a][j]:
            c0+=red[b][j] and red[b][i] and red[c][i] and red[c][h] and red[d][h] and red[d][g] and red[e][g] and red[e][f]
            c1+=red[a][i] and red[b][i] and red[b][h] and red[c][h] and red[c][g] and red[d][g] and red[d][f] and red[e][f]
    cyc=sum((i,j) in B and (j,k) in B and (k,l) in B and (i,l) in B for i,j,k,l in combinations(range(31),4))
    print('candidate certificate',c0,c1,cyc,flush=True)
    assert (c0,c1,cyc)==(0,0,0)

def run(batch,budget=150000):
    q,E=graph(31);bc=len(q.f);bn=q.n
    start=time.monotonic();done=[];open_=[];adds=0
    for w,t in batch:
        q.n=bn;del q.f[bc:];extend(q,E,w,t)
        with Glucose4(bootstrap_with=q.f,with_proof=True) as s:
            s.conf_budget(budget);ans=s.solve_limited()
            if ans is True:verify_model(set(s.get_model()),E);return
            if ans is None:open_.append((w,t));continue
            a,sha=check(q.f,s.get_proof() or [])
            adds+=a;done.append((w,t,sha))
        if len(done)%10==0:print('checked',len(done),'open',len(open_),'s',round(time.monotonic()-start,1),flush=True)
    print('END',len(done),'verified',adds,'additions','aggregate',hashlib.sha256(repr(done).encode()).hexdigest(),
          'open',open_,'s',round(time.monotonic()-start,2),flush=True)
'''
# Correct the parenthesization of the circular-side comparison before compilation.
src=src.replace('if (((pos[x]-pos[t])%n<(pos[y]-pos[t])%n)!=(types[y-k]%2==0)):',
                'if ((pos[x]-pos[t])%n < (pos[y]-pos[t])%n) != (types[y-k]%2==0):')
exec(src)
B=list(branches())
assert len(B)==1257
print('SOURCE',base64.b85encode(zlib.compress(src.encode(),9)).decode(),flush=True)
run([(w,t) for w,t in B if len(w)==18 and t>=7])
```
