```python
from itertools import combinations
from collections import Counter
import ctypes, subprocess, tempfile, time
from pathlib import Path
from pysat.solvers import Glucose4
from pysat.card import CardEnc,EncType

# Fixed ordered slots per linear gap, with prefix occupancy. The two
# possible outsider directions in a single gap are NOT ordered.
cpp=r'''
#include <algorithm>
using namespace std;using U=unsigned;
U B(int i){return 1u<<i;}
extern "C" bool test(const char*w,int d,int t,const int*ts,int m,U*r,U*b){
 int n=d+1+m,z[31],h=0,p=0;U full=B(n)-1;
 for(int g=0;g<=d+1;++g){
  for(int j=0;j<m;++j)if(ts[j]/2==g)z[p++]=d+1+j;
  if(g<=d){if(g==t){h=p;z[p++]=d;}else z[p++]=g<t?d-t+g:g-t-1;}
 }
 for(int i=0;i<n;++i)r[i]=b[i]=0;
 for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
  int x=min(z[i],z[j]),y=max(z[i],z[j]);U*v=nullptr;
  if(y==d)v=b;else if(x==d)v=r;
  else if(y<d&&(w[x]!='A'||w[y]!='B'))v=r;
  else if(x<d&&y>d){
   int a=z[i]==x?i:j,o=i+j-a;
   if(((a-h+n)%n<(o-h+n)%n)!=(ts[y-d-1]%2==0))v=r;
  }
  if(v){v[i]|=B(j);v[j]|=B(i);}
 }
 for(;;){
  U nr[31]={},nb[31]={};int def=0;
  for(int i=0;i<n;++i){
   int deg=__builtin_popcount(b[i]);if((r[i]&b[i])||deg>d)return false;
   def+=max(0,__builtin_popcount(r[i])+d-30);
   if(deg==d)nr[i]|=full&~(b[i]|B(i));
  }
  if(def>31*d-506)return false;
  int L[31][31]={},R[31][31]={},A[31][31]={},C[31][31]={};
  for(int s=2;s<n;++s)for(int i=0,j=s;j<n;++i,++j){
   L[i][j]=max(L[i+1][j],(r[i+1]&B(j))?1+R[i+1][j]:0);
   R[i][j]=max(R[i][j-1],(r[i]&B(j-1))?1+L[i][j-1]:0);
  }
  for(int s=n-1;s>=1;--s)for(int i=0,j=s;j<n;++i,++j){
   if(j+1<n)A[i][j]=max(A[i][j+1],(r[i]&B(j+1))?1+C[i][j+1]:0);
   if(i)C[i][j]=max(C[i-1][j],(r[j]&B(i-1))?1+A[i-1][j]:0);
   if(max(L[i][j]+A[i][j],R[i][j]+C[i][j])>=8){
    if(r[i]&B(j))return false;
    nb[i]|=B(j);nb[j]|=B(i);
   }
   U in=(B(j)-1)&~(B(i+1)-1),out=full&~(in|B(i)|B(j)),cm=b[i]&b[j],f=0;
   if((cm&in)&&(cm&out))return false;
   if(cm&in)f|=out;
   if(cm&out)f|=in;
   nr[i]|=f&b[j];nr[j]|=f&b[i];
  }
  bool change=false;
  for(int i=0;i<n;++i){
   U x=nr[i]&~r[i];if(x||(nb[i]&~b[i]))change=true;
   for(;x;x&=x-1)r[__builtin_ctz(x)]|=B(i);
   r[i]|=nr[i];b[i]|=nb[i];
  }
  if(!change)return true;
 }
}
'''
td=tempfile.TemporaryDirectory();p=Path(td.name);(p/'c.cc').write_text(cpp)
subprocess.run(['c++','-std=c++17','-O3','-fPIC','-shared',str(p/'c.cc'),'-o',str(p/'c.so')],check=True)
lib=ctypes.CDLL(str(p/'c.so'));I=ctypes.c_int;U=ctypes.c_uint32;P=ctypes.POINTER
lib.test.argtypes=[ctypes.c_char_p,I,I,P(I),I,P(U),P(U)];lib.test.restype=ctypes.c_bool

def project(w,t,ts):
    k=len(w)+1;n=k+len(ts);r=(U*n)();b=(U*n)()
    if not lib.test(w.encode(),k-1,t,(I*len(ts))(*ts),len(ts),r,b):return None
    ids=[]
    for g in range(k+1):
        ids.extend(k+j for j,x in enumerate(ts) if x//2==g)
        if g<k:ids.append(g)
    pos=[ids.index(i) for i in range(n)]
    return {(i,j):((b[pos[i]]>>pos[j])&1)-((r[pos[i]]>>pos[j])&1) for i,j in combinations(range(n),2)}

def build(w,t):
    d=len(w);k=d+1;m=31-k;core=project(w,t,[])
    one={};cap={};many={}
    for x in range(2*(k+1)):
        lim=min(m,10-t) if d==17 and x//2<=t else m
        if not lim:continue
        z=project(w,t,[x])
        if z is None:continue
        one[x]=z;many[x,1]=z;lo=1;hi=lim+1
        while hi-lo>1:
            h=(lo+hi)//2;z=project(w,t,[x]*h)
            if z is None:hi=h
            else:lo=h
        cap[x]=lo
    pair={(x,y):project(w,t,[x,y]) for x in cap for y in cap if x//2<=y//2}
    f=[];nv=1
    def new():
        nonlocal nv
        nv+=1;return nv
    def add(*c):
        if 1 not in c:f.append([v for v in c if v!=-1])
    f.append([1])
    def card(l,z,lower=False):
        nonlocal nv
        if not lower and len(l)<=z:return
        if lower and len(l)<z:add();return
        ff=(CardEnc.atleast if lower else CardEnc.atmost)(lits=l,bound=z,top_id=nv,encoding=EncType.seqcounter)
        nv=max(nv,ff.nv);f.extend(ff.clauses)
    seq=[];pres=[];typ=[];group={};G=[];occ={x:[] for x in cap}
    for g in range(k+1):
        xs=[x for x in cap if x//2==g];gs=[]
        sz=min(m,sum(cap[x] for x in xs),10-t if d==17 and g<=t else m)
        for h in range(sz):
            i=len(seq);gs.append(i);seq.append(-1);G.append(g)
            u=new();pres.append(u)
            if h:add(-u,pres[i-1])
            v={x:(u if len(xs)==1 else new()) for x in xs};typ.append(v)
            if len(xs)==2:
                a,b=v.values();add(-a,u);add(-b,u);add(-u,a,b);add(-a,-b)
            for x,a in v.items():occ[x].append(a)
        group[g]=gs
        if g<k:seq.append(g);pres.append(1);typ.append({});G.append(-1)
    n=len(seq);slots=[i for i in range(n) if seq[i]<0]
    card([pres[i] for i in slots],m,True)
    if d==17:card([pres[i] for i in slots if G[i]<=t],10-t)
    for x in cap:
        if len(occ[x])>cap[x]:card(occ[x],cap[x])
    use={x:new() for x in cap}
    for x in cap:
        for a in occ[x]:add(-a,use[x])
        add(-use[x],*occ[x])
    for (x,y),z in pair.items():
        if z is None and x!=y and (x//2!=y//2 or pair[y,x] is None):add(-use[x],-use[y])
    # R,B mean a PRESENT red/blue edge. Inactive edges may both be false.
    R=[[-1]*n for _ in seq];B=[[-1]*n for _ in seq]
    def edge(i,j,signs):
        red=(-1 not in signs and 0 not in signs)
        blue=(1 not in signs and 0 not in signs)
        if red and blue:
            add(-pres[i],-pres[j]);return -1,-1
        if red or blue:
            if pres[i]==1:v=pres[j]
            elif pres[j]==1:v=pres[i]
            elif G[i]==G[j]:v=pres[j]
            else:
                v=new();add(-pres[i],-pres[j],v)
            return (-1,v) if red else (v,-1)
        if pres[i]==pres[j]==1:
            b=new();return -b,b
        r=new();b=new();add(-pres[i],-pres[j],r,b);return r,b
    for i,j in combinations(range(n),2):
        a,b=seq[i],seq[j]
        if min(a,b)>=0:opts=[((),core[a,b])]
        elif max(a,b)>=0:
            o=j if a>=0 else i;c=max(a,b)
            opts=[((v,),one[x][c,k]) for x,v in typ[o].items()]
        else:
            opts=[]
            for x,u in typ[i].items():
                for y,v in typ[j].items():
                    z=pair[x,y]
                    if z is None:add(-u,-v)
                    else:opts.append(((u,v),z[k,k+1]))
        r,bl=edge(i,j,{sg for _,sg in opts})
        R[i][j]=R[j][i]=r;B[i][j]=B[j][i]=bl
        for cond,sg in opts:
            if sg and 0 in {s for _,s in opts} or sg and len({s for _,s in opts})>1:
                add(*[-u for u in cond],bl if sg==1 else r)
        if a>=0 and b>=0 and not core[a,b]:
            for x,z in one.items():
                sg=z[a,b]
                if sg:add(-use[x],bl if sg==1 else r)
    for i,j in combinations(range(n),2):
        inner=[];outer=[]
        for h in range(n):
            if -1 not in (B[i][h],B[j][h]):
                (inner if i<h<j else outer).append(h)
        if not inner or not outer:continue
        v=new()
        for hs,u in [(inner,v),(outer,-v)]:
            for h in hs:add(-B[i][h],-B[j][h],u)
    L=H=None
    for h in range(2,11):
        l=[[-1]*n for _ in seq];rr=[[-1]*n for _ in seq]
        for s in range(h-1,n):
            for i in range(n-s):
                j=i+s
                for D,old,inner in [(l,l[i][j-1],1 if h==2 else H[i+1][j]),
                                    (rr,rr[i+1][j],1 if h==2 else L[i][j-1])]:
                    e=R[i][j]
                    if h==10:
                        add(-e,-inner);continue
                    if -1 in (e,inner) or old==1:D[i][j]=old;continue
                    if old==-1 and (e==1 or inner==1):
                        D[i][j]=inner if e==1 else e;continue
                    u=D[i][j]=new()
                    add(-e,-inner,u);add(-old,u)
        L,H=l,rr
    return f,seq,pres,B,len(slots)

cases=[('AAABAABAABBABBBBB',0),('AAAABBAAABBABBBBB',8),('AABAABAABBAABBBBB',5),
       ('AAAAAAAABBBBBABBB',1),('AAAAAABAABBBBBBAB',1),('AAAAAAAAABBBBBBBB',0),
       ('AAAAAAAAABBBBBBBBB',9),('AAAAABAABBAABBBBBB',0),('AAAAAABBABABABBBBB',5)]
for w,t in cases:
    start=time.monotonic();f,z,pres,B,ns=build(w,t)
    with Glucose4(bootstrap_with=f,with_proof=False) as s:
        setup=time.monotonic()-start;s.conf_budget(60000);ans=s.solve_limited()
        print(w,t,'slots',ns,'clauses',len(f),'answer',ans,'conflicts',s.accum_stats()['conflicts'],
              'setup/solve',round(setup,3),round(time.monotonic()-start-setup,3),flush=True)
        if ans is True:
            M=set(s.get_model());take=[i for i,u in enumerate(pres) if u in M and z[i]<0][:30-len(w)]
            order=sorted(take+[i for i,x in enumerate(z) if x>=0])
            assert len(order)==31
            print('BLUE',[(i,j) for i,j in combinations(range(31),2) if B[order[i]][order[j]] in M],flush=True)
            break
```
