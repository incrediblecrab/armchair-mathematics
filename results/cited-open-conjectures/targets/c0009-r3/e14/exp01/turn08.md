```python
from itertools import combinations
from collections import Counter
import ctypes, subprocess, tempfile, time, random
from pathlib import Path
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType

# Named core vertices and named outsiders each form an increasing chain.
# The type of each outsider specifies its gap and its allowed blue side.
# No physical-position-to-edge multiplexers are needed.
cpp=r'''
#include <algorithm>
#include <cstdint>
using namespace std; using U=uint32_t;
U bit(int i){return U(1)<<i;}
extern "C" bool closeg(int n,int d,U*r,U*b){
 U full=bit(n)-1;
 for(;;){
  U nr[31]={},nb[31]={};int def=0;
  for(int i=0;i<n;++i){
   int deg=__builtin_popcount(b[i]);
   if((r[i]&b[i])||deg>d)return false;
   def+=max(0,__builtin_popcount(r[i])+d-30);
   if(deg==d)nr[i]|=full&~(b[i]|bit(i));
  }
  if(def>31*d-506)return false;
  int L[31][31]={},R[31][31]={},A[31][31]={},C[31][31]={};
  for(int s=2;s<n;++s)for(int i=0,j=s;j<n;++i,++j){
   L[i][j]=max(L[i+1][j],(r[i+1]&bit(j))?1+R[i+1][j]:0);
   R[i][j]=max(R[i][j-1],(r[i]&bit(j-1))?1+L[i][j-1]:0);
  }
  for(int s=n-1;s>=1;--s)for(int i=0,j=s;j<n;++i,++j){
   if(j+1<n)A[i][j]=max(A[i][j+1],(r[i]&bit(j+1))?1+C[i][j+1]:0);
   if(i)C[i][j]=max(C[i-1][j],(r[j]&bit(i-1))?1+A[i-1][j]:0);
   if(max(L[i][j]+A[i][j],R[i][j]+C[i][j])>=8){
    if(r[i]&bit(j))return false;
    nb[i]|=bit(j);nb[j]|=bit(i);
   }
   U in=(bit(j)-1)&~(bit(i+1)-1),out=full&~(in|bit(i)|bit(j)),cm=b[i]&b[j],f=0;
   if((cm&in)&&(cm&out))return false;
   if(cm&in)f|=out;
   if(cm&out)f|=in;
   nr[i]|=f&b[j];nr[j]|=f&b[i];
  }
  bool change=false;
  for(int i=0;i<n;++i){
   U x=nr[i]&~r[i];if(x||(nb[i]&~b[i]))change=true;
   for(;x;x&=x-1)r[__builtin_ctz(x)]|=bit(i);
   r[i]|=nr[i];b[i]|=nb[i];
  }
  if(!change)return true;
 }
}
'''
tmp=tempfile.TemporaryDirectory()
p=Path(tmp.name)
(p/'c.cc').write_text(cpp)
subprocess.run(['c++','-std=c++17','-O3','-fPIC','-shared',str(p/'c.cc'),'-o',str(p/'c.so')],check=True)
lib=ctypes.CDLL(str(p/'c.so'));U=ctypes.c_uint32
lib.closeg.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.POINTER(U),ctypes.POINTER(U)]
lib.closeg.restype=ctypes.c_bool

def project(w,t,types):
    d=len(w);k=d+1;n=k+len(types)
    seq=[]
    for g in range(k+1):
        seq.extend(k+i for i,x in enumerate(types) if x//2==g)
        if g<k:seq.append(g)
    pos=[seq.index(i) for i in range(n)]
    r=(U*n)();b=(U*n)()
    for i,j in combinations(range(n),2):
        u,v=seq[i],seq[j];x,y=sorted((u,v))
        if x==t or y==t: e=b if y<k else r
        elif y<k:
            a,c=sorted(((x-t-1)%k,(y-t-1)%k))
            e=None if w[a]=='A' and w[c]=='B' else r
        elif x<k:
            before=(pos[x]-pos[t])%n<(pos[y]-pos[t])%n
            e=None if before==(types[y-k]%2==0) else r
        else:e=None
        if e is not None:e[i]|=1<<j;e[j]|=1<<i
    if not lib.closeg(n,d,r,b):return None
    return {(i,j):((b[pos[i]]>>pos[j])&1)-((r[pos[i]]>>pos[j])&1) for i,j in combinations(range(n),2)}

def branches():
    for a,b in [(8,9),(9,8),(9,9)]:
        d=a+b;W=[]
        for aa in combinations(range(d),a):
            w=['B']*d
            for i in aa:w[i]='A'
            f=k=0
            for c in w:
                if c=='A':f+=1
                elif f:f-=1;k+=1
            if k==min(a,b):W.append(''.join(w))
        assert len(W)==4862
        M=(1<<len(W))-1
        A=[sum(1<<j for j,w in enumerate(W) if w[i]=='A') for i in range(d)]
        for t in range(11 if d==17 else 10):
            o=list(range(d-t,d))+list(range(d-t))
            e=[[M&~(A[min(i,j)]&~A[max(i,j)]) for j in o] for i in o]
            L=R=[[M]*d for i in o]
            for h in range(2,11):
                l=[[0]*d for i in o];r=[[0]*d for i in o]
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

class CNF:
    def __init__(self):self.n=0;self.f=[]
    def new(self):self.n+=1;return self.n
    def add(self,*l):self.f.append(list(l))
    def cap(self,l,k):
        if len(l)<=k:return
        ff=CardEnc.atmost(lits=l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,ff.nv);self.f.extend(ff.clauses)

def build(w,t,full=True):
    q=CNF();n=31;d=len(w);k=d+1;m=n-k
    E=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):E[i][j]=E[j][i]=q.new()
    core=project(w,t,[])
    for (i,j),s in core.items():
        if s:q.add(s*E[i][j])
    singles={};caps={}
    for x in range(2*(k+1)):
        lim=min(m,10-t) if d==17 and x//2<=t else m
        if not lim:continue
        one=project(w,t,[x])
        if one is None:continue
        singles[x]=one;lo=1;hi=lim+1
        while hi-lo>1:
            h=(lo+hi)//2
            if project(w,t,[x]*h) is None:hi=h
            else:lo=h
        caps[x]=lo
    def mx(gs):
        bef=sum(c for x,c in caps.items() if x//2 in gs and x//2<=t)
        aft=sum(c for x,c in caps.items() if x//2 in gs and x//2>t)
        return aft+(min(bef,10-t) if d==17 else bef)
    V=[{x:q.new() for x in caps if mx(range(x//2+1))>j and mx(range(x//2,k+1))>m-1-j} for j in range(m)]
    use={x:q.new() for x in caps}
    for x,c in caps.items():
        vs=[u[x] for u in V if x in u];q.cap(vs,c)
        for v in vs:q.add(-v,use[x])
        q.add(-use[x],*vs)
        for (i,j),s in singles[x].items():
            if j<k and s and not core[i,j]:q.add(-use[x],s*E[i][j])
    gaps=[]
    for j,u in enumerate(V):
        q.add(*u.values());q.cap(list(u.values()),1)
        gs={}
        for g in sorted(set(x//2 for x in u)):
            ls=[v for x,v in u.items() if x//2==g]
            gs[g]=q.new()
            for v in ls:q.add(-v,gs[g])
            q.add(-gs[g],*ls)
        gaps.append(gs)
        for x,v in u.items():
            for i in range(k):
                s=singles[x][i,k]
                if s:q.add(-v,s*E[i][k+j])
        if j:
            for g,v in gs.items():q.add(-v,*[z for h,z in gaps[j-1].items() if h<=g])
    if d==17:
        for j in range(10-t,m):
            for g,v in gaps[j].items():
                if g<=t:q.add(-v)
    for x in caps:
        for y in caps:
            if x//2>y//2:continue
            pp=project(w,t,[x,y])
            for i,j in combinations(range(m),2):
                if x not in V[i] or y not in V[j]:continue
                guard=[-V[i][x],-V[j][y]]
                if pp is None:q.add(*guard);continue
                s=pp[k,k+1]
                if s:q.add(*guard,s*E[k+i][k+j])
                for a in range(k):
                    for l,u,z in [(k,i,x),(k+1,j,y)]:
                        s=pp[a,l]
                        if s and not singles[z][a,k]:q.add(*guard,s*E[a][k+u])
    # T[a,j] means core a is before outsider j.
    T={}
    for a in range(k):
        for j,gs in enumerate(gaps):
            u=T[a,j]=q.new()
            for g,v in gs.items():q.add(-v,u if a<g else -u)
    diag={(i,j):q.new() for i,j in combinations(range(n),2)}
    for abc in combinations(range(n),3):
        i,j,h=abc
        if h<k or i>=k:orders=[(abc,[])]
        elif j<k:
            z=h-k
            orders=[((h,i,j),[T[i,z]]),((i,h,j),[-T[i,z],T[j,z]]),((i,j,h),[-T[j,z]])]
        else:
            u=j-k;v=h-k
            orders=[((i,j,h),[-T[i,u]]),((j,i,h),[T[i,u],-T[i,v]]),((j,h,i),[T[i,v]])]
        for (a,b,c),guard in orders:
            for u,v,h,sgn in [(a,c,b,1),(a,b,c,-1),(b,c,a,-1)]:
                q.add(*guard,-E[u][h],-E[v][h],sgn*diag[tuple(sorted((u,v)))])
    if not full:return q,E,V
    # In each allowed merge, the following forward arcs include every
    # consecutive pair of its true linear order and no backward arc.
    arcs=[(i,i+1,[]) for i in range(n-1) if i!=k-1]
    for j,gs in enumerate(gaps):
        for g,v in gs.items():
            if g:arcs.append((g-1,k+j,[-v]))
            if g<k:arcs.append((k+j,g,[-v]))
    def possible(a,b):
        if (a<k)==(b<k):return a<b
        if a<k:return any(a<g for g in gaps[b-k])
        return any(g<=b for g in gaps[a-k])
    pairs=[(a,b) for a in range(n) for b in range(n) if possible(a,b)]
    prev=None
    for h in range(2,11):
        # I[orientation,a,b]: path starts at a, next is toward b and
        # may equal b. S uses the same range but strictly excludes b.
        I={};S={}
        for a,b in pairs:
            for key,rev in [((0,a,b),(1,b,a)),((1,b,a),(0,a,b))]:
                start,end=key[1:]
                guard=[] if (a<k)==(b<k) else ([-T[a,b-k]] if a<k else [T[b,a-k]])
                lits=guard+[E[a][b]]+([] if h==2 else [-prev[rev]])
                if h==10:q.add(*lits);continue
                iv=I[key]=q.new();sv=S[key]=q.new()
                q.add(*lits,iv);q.add(-sv,iv)
        if h<10:
            for u,v,g in arcs:
                for a in range(n):
                    for old,new in [((0,a,u),(0,a,v)),((1,a,v),(1,a,u))]:
                        if old in I and new in S:q.add(*g,-I[old],S[new])
        prev=S
    return q,E,V

B=list(branches());assert len(B)==1257
rng=random.Random(3104)
for a,b in [(8,9),(9,8),(9,9)]:
    group=[u for u in B if u[0].count('A')==a and u[0].count('B')==b]
    for w,t in rng.sample(group,6):
        start=time.monotonic();q,E,V=build(w,t)
        with Glucose4(bootstrap_with=q.f,with_proof=True) as s:
            s.conf_budget(30000);ans=s.solve_limited()
            print(w,t,'clauses',len(q.f),'answer',ans,'conflicts',s.accum_stats()['conflicts'],
                  'sec',round(time.monotonic()-start,3),flush=True)
            if ans is True:
                M=set(s.get_model());k=len(w)+1
                x=[next(x for x,v in u.items() if v in M) for u in V]
                order=[]
                for g in range(k+1):
                    order.extend(k+j for j,y in enumerate(x) if y//2==g)
                    if g<k:order.append(g)
                print('BLUE',[(i,j) for i,j in combinations(range(31),2) if E[order[i]][order[j]] in M],flush=True)
                raise SystemExit
```
