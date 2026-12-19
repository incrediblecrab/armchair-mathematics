```python
from functools import lru_cache
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from tempfile import TemporaryDirectory
from pathlib import Path
from array import array
from time import monotonic
import subprocess
import numpy as np

# Apply the certified eight fan minima and the two end-edge types from
# turns 5 and 10 to the two inequivalent target positions on a six-seam.
# Recompute the representatives' joint masks directly on their graphs.
k=6
words=("0","1","00","01","10","000","010","0000")
sat=[15 if x.bit_count()>=3 else x for x in range(16)]

def maxrows(S):
    out=[]
    for x in sorted(set(S),key=int.bit_count,reverse=True):
        if not any((x|y)==y for y in out): out.append(x)
    return tuple(sorted(out))

def fan(word):
    l=len(word); n=l+2
    faces=[(0,i,i+1) for i in range(1,l+1)]
    for i,e in enumerate(word,1):
        if e=="1":
            faces.append((i,i+1,n)); n+=1
    N=[{w for f in faces if v in f for w in f if w!=v} for v in range(n)]
    ports=(0,1,l+1); inside=[v for v in range(n) if v not in ports]
    tables=defaultdict(list)
    for c in product(range(4),repeat=n):
        m=[sum(1<<a for a in {c[w] for w in s}) for s in N]
        if all(m[v].bit_count()>=min(3,len(N[v])) for v in inside):
            tables[tuple(c[v] for v in ports)].append(sum(sat[m[v]]<<(4*i) for i,v in enumerate(ports)))
    return {p:maxrows(tables[p]) for p in product(range(4),repeat=3)}

fans=[fan(w) for w in words]

@lru_cache(None)
def pocket(a,b):
    if b==a+1:return ((),)
    return tuple(L+R+((a,x,b),) for x in range(a+1,b)
                 for L in pocket(a,x) for R in pocket(x,b))

def catalog(j):
    ops=[(-1,-1,0,0,0)]; index={}; end=[]; chord=[]
    def add(prev,op,a=0,b=0,c=0):
        key=prev,op,a,b,c
        r=index.get(key)
        if r is None: r=index[key]=len(ops); ops.append(key)
        return r
    cb={e:1<<i for i,e in enumerate(combinations(range(k),2))}
    for subset in range(1<<(k-2)):
        X=(0,)+tuple(i for i in range(1,k-1) if subset>>(i-1)&1)+(k-1,)
        E=list(zip(X,X[1:])); chains=[]
        for pieces in product(*(pocket(a,b) for a,b in E)):
            F=sum(pieces,())
            ch=sum(cb[e] for e in set(E)|{e for f in F for e in combinations(f,2)}
                   if e[1]>e[0]+1)
            for ms in product(*[(0,) if j in f or j+1 in f else (0,1) for f in F]):
                chains.append((tuple(zip(F,ms)),ch))
        def grow(t,z,left):
            a,b=E[t]
            for m in ((0,) if j in (a,b) or j+1 in (a,b) else (0,1)):
                w=add(z,1,a,b,m)
                if t+1<len(E):
                    for fanid in range(9):
                        grow(t+1,add(w,2,b,fanid) if fanid else w,left)
                else:
                    for right in (0,1):
                        need=2 if len(E)==1 and not (left or right or m) else 3
                        u=add(w,3,b,right,need)
                        for pm,ch in chains:
                            v=u
                            for (i,h,l),mk in pm:v=add(v,4,i,h,l+8*mk)
                            end.append(v);chord.append(ch)
        for left in (0,1):grow(0,add(0,0,0,left),left)
    return ops,end,chord

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <map>
#include <string>
#include <vector>
#include <cstdlib>
using namespace std;
using U=uint32_t;
using V=vector<U>;
const int k=6, sy=4*k, sc=sy+4;
const U low=(1u<<sy)-1;
int c[k],sat[16];
V fan[9][4][4][4];
int pc(U x){return __builtin_popcount(x);}
U put(U x,int i,int m){
 int s=4*i;return (x&~(15u<<s)) | (U(sat[((x>>s)&15)|m])<<s);
}
void maximal(V& S){
 sort(S.begin(),S.end());S.erase(unique(S.begin(),S.end()),S.end());
 sort(S.begin(),S.end(),[](U x,U y){
  if((x>>sc)!=(y>>sc))return (x>>sc)<(y>>sc);return pc(x)>pc(y);
 });
 int h=0,first=0,last=-1;
 for(U x:S){
  int y=x>>sc;if(y!=last){last=y;first=h;}
  bool dom=false;for(int a=first;a<h;a++)if((x|S[a])==S[a]){dom=true;break;}
  if(!dom)S[h++]=x;
 }
 S.resize(h);sort(S.begin(),S.end());
}
V trans(const V& L,int op,int a,int b,int m){
 V R;if(L.empty())return R;
 if(op==0){
  for(int y=0;y<4;y++)if(!b||y!=c[a]) for(int e=0;e<(b?4:1);e++){
   int z=b?(1<<e):0;
   R.push_back((U(y)<<sc)|(U((1<<c[a])|z)<<sy)|(U((1<<y)|z)<<(4*a)));
  }
 }else if(op==4){
  int v=m%8,f=m/8,A=c[a],B=c[b],C=c[v];
  if(f&&(A==B||A==C||B==C))return R;
  for(U x:L){
   x=put(x,a,f?15:(1<<B)|(1<<C));x=put(x,b,f?15:(1<<A)|(1<<C));
   R.push_back(put(x,v,f?15:(1<<A)|(1<<B)));
  }
 }else for(U x:L){
  int y=x>>sc,ym=(x>>sy)&15;
  if(op==1){
   int v=c[a],w=c[b];if(m&&(v==w||v==y||w==y))continue;
   x=put(x,a,m?15:(1<<w)|(1<<y));x=put(x,b,m?15:(1<<v)|(1<<y));
   R.push_back(put(x,k,m?15:(1<<v)|(1<<w)));
  }else if(op==2){
   for(int d=0;d<4;d++)for(U s:fan[b][c[a]][y][d]){
    if(pc(ym|((s>>4)&15))>=3)
     R.push_back(put(x&low,a,s&15)|(U(d)<<sc)|((s>>8)<<sy));
   }
  }else{
   if(b&&y==c[a])continue;
   for(int e=0;e<(b?4:1);e++){
    int z=b?(1<<e):0;
    if(pc(ym|(1<<c[a])|z)>=m)R.push_back(put(x&low,a,(1<<y)|z));
   }
  }
 }
 maximal(R);return R;
}
void readv(FILE* f,void* p,size_t n){if(fread(p,4,n,f)!=n)exit(3);}
void emit(U x){fwrite(&x,4,1,stdout);}
int main(int argc,char** argv){
 FILE *f=fopen(argv[1],"rb");for(int i=0;i<k;i++)c[i]=argv[2][i]-'0';
 for(int i=0;i<16;i++)sat[i]=pc(i)>=3?15:i;
 for(int h=1;h<=8;h++)for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int d=0;d<4;d++){
  int n;readv(f,&n,1);auto &s=fan[h][a][b][d];s.resize(n);readv(f,s.data(),n);
 }
 int no,ns;readv(f,&no,1);readv(f,&ns,1);
 vector<array<int,5>> ops(no-1);readv(f,ops.data(),5*(no-1));
 vector<int> ends(ns),state(no);readv(f,ends.data(),ns);fclose(f);
 vector<V> tabs={{0}};map<V,int> idx;idx[tabs[0]]=0;map<array<int,5>,int> memo;
 int i=0;
 for(auto key:ops){
  i++;key[0]=state[key[0]];auto it=memo.find(key);
  if(it!=memo.end()){state[i]=it->second;continue;}
  auto [w,o,a,b,d]=key;
  V ans=trans(tabs[w],o,a,b,d);
  auto [r,ins]=idx.emplace(ans,tabs.size());if(ins)tabs.push_back(ans);
  state[i]=memo[key]=r->second;
 }
 map<int,int> look;vector<int> used;
 for(int &a:ends){
  int z=state[a];auto [d,ins]=look.emplace(z,used.size());
  if(ins)used.push_back(z);a=d->second;
 }
 emit(used.size());for(int t:used){emit(tabs[t].size());for(U x:tabs[t])emit(x);}
 fwrite(ends.data(),4,ends.size(),stdout);
}
'''

def lookup(w,p):
    data=subprocess.check_output([w/"calc",w/"data",p])
    ar=np.frombuffer(data,dtype=np.uint32); nt=int(ar[0]);tabs=[];i=1
    for _ in range(nt):
        n=int(ar[i]);tabs.append(tuple(map(int,ar[i+1:i+1+n])));i+=n+1
    I=ar[i:].astype(np.uint16 if nt<65536 else np.uint32)
    rows=sorted({y for t in tabs for y in t})
    ids={y:1<<h for h,y in enumerate(rows)}
    own=[sum(ids[y] for y in t) for t in tabs]
    allow=[]
    for v in range(k):
        buckets=[0]*16
        for y,b in ids.items(): buckets[(y>>(4*v))&15]|=b
        allow.append([sum(b for m,b in enumerate(buckets) if (a|m).bit_count()>=3) for a in range(16)])
    neighbors={}
    for x in rows:
        mask=(1<<len(rows))-1
        for v in range(k):mask &= allow[v][(x>>(4*v))&15]
        neighbors[x]=mask
    bad=np.empty((nt,nt),dtype=bool)
    for h,t in enumerate(tabs):
        ok=0
        for x in t:ok |= neighbors[x]
        bad[h]=[not bool(ok&u) for u in own]
    assert np.array_equal(bad,bad.T)
    return I,bad

def traceorder():
    ts=[''.join(map(str,p)) for p in product(range(4),repeat=k) if
        p[0]==0 and all(p[i]<=1+max(p[:i]) for i in range(1,k))]
    first="012301 012310 012312 012013 012031 012032 010213 012313 012323 010232 010123 012121 010212 012131 012103 011232 010023 012232 010121".split()
    return first+sorted(set(ts)-set(first),key=lambda p:(sum(x==y for x,y in zip(p,p[1:])),
                                              sum(x==y for x,y in zip(p,p[2:])),p))

def solve(j,w):
    ops,end,C=catalog(j); ns=len(C)
    with (w/"data").open("wb") as f:
        for F in fans:
            for p in product(range(4),repeat=3):
                r=F[p];array('I',(len(r),*r)).tofile(f)
        array('I',(len(ops),ns)).tofile(f)
        np.array(ops[1:],dtype=np.int32).tofile(f)
        array('I',end).tofile(f)
    by=defaultdict(list)
    for i,ch in enumerate(C):by[ch].append(i)
    total=sum(len(a)*len(b) for c,a in by.items() for d,b in by.items() if not c&d)
    print("SIX-POLYGON j,DAG nodes,side reps,simple ordered reps",j,len(ops),ns,total,flush=True)
    # First certify whole blocks of at most 32 opponents at once. A failed
    # block test is inconclusive; its actual constituent pairs are kept.
    groups=[]; gc=[]
    for c,a in by.items():
        for h in range(0,len(a),32):
            groups.append(np.array(a[h:h+32],dtype=np.int32));gc.append(c)
    gb=defaultdict(int)
    for h,c in enumerate(gc):gb[c]|=1<<h
    legal={c:sum(b for g,b in gb.items() if not c&g) for c in by}
    P=[legal[c] for c in C]
    del ops
    hist=[];sparse=False
    def thin(L,R,I,bad):
        keep=bad[I[L],I[R]]
        return L[keep],R[keep]
    def positions(x):
        while x:
            b=x&-x;yield b.bit_length()-1;x-=b
    def expand(P):
        eq=defaultdict(list)
        for h,x in enumerate(P):
            if x:eq[x].append(h)
        LL=[];RR=[]
        for x,left in eq.items():
            right=np.concatenate([groups[g] for g in positions(x)])
            LL.append(np.repeat(np.array(left,dtype=np.int32),len(right)))
            RR.append(np.tile(right,len(left)))
        return np.concatenate(LL),np.concatenate(RR)
    t0=monotonic()
    for z,p in enumerate(traceorder(),1):
        I,bad=lookup(w,p)
        if sparse:
            L,R=thin(L,R,I,bad); left=len(L);label="exact remaining"
        else:
            hist.append((I,bad))
            nt=len(bad);present=[0]*nt
            for g,aa in enumerate(groups):
                mask=1<<g
                for a in set(I[aa].tolist()):present[a]|=mask
            keep=[]
            for row in bad:
                b=0
                for a in np.flatnonzero(row):b |= present[a]
                keep.append(b)
            memo={};Q=[]
            for prev,t in zip(P,I.tolist()):
                key=id(prev),t
                if key not in memo:memo[key]=prev&keep[t]
                Q.append(memo[key])
            P=Q
            left=32*sum(a.bit_count()*n for a,n in Counter(P).items());label="block upper bound"
            if 0<left<=4000000:
                L,R=expand(P)
                for ii,bb in hist:
                    L,R=thin(L,R,ii,bb)
                    if not len(L):break
                hist.clear();P=[];Q=[];memo={};sparse=True
                left=len(L);label="exact remaining"
        if z in (1,5,10,19,40,80,120,160) or not left:
            print("j,trace#",j,z,p,label,left,"seconds",round(monotonic()-t0,1),flush=True)
        if not left:
            print("RESULT six-seam polygons",j,"joined",total,"unwitnessed",0,flush=True)
            return
    if not sparse:
        # Exact fallback in bounded batches if block-level certification
        # was too conservative, even after all traces.
        failed=0
        for start in range(0,ns,64):
            block=P[start:start+64]
            if not any(block):continue
            L,R=expand(block);L+=start
            for ii,bb in hist:
                L,R=thin(L,R,ii,bb)
                if not len(L):break
            if len(L) and failed==0:print("first residual side ids",int(L[0]),int(R[0]),flush=True)
            failed+=len(L)
    else:
        failed=len(L)
        if failed:print("first residual side ids",int(L[0]),int(R[0]),flush=True)
    print("RESULT six-seam polygons",j,"joined",total-failed,"unwitnessed",failed,flush=True)

with TemporaryDirectory(prefix="six_polygon_seam_") as d:
    w=Path(d);(w/"x.cc").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",w/"x.cc","-o",w/"calc"],check=True)
    for j in (2,1):solve(j,w)
```
