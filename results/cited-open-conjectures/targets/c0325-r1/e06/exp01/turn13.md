```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, json, shutil, subprocess, time, zlib
import numpy as np

# Audit the hard residual catalog with raw alternating brackets: no affine
# chart, prescribed column order, or reorientation symmetry breaking.
s = """
eNqNVluW7CAI3JAfCj7X0mf2v40LCqWZm6Tno09XrAIEFf18Ph/Kgaj9hE+rIeX+I+iTWuAaWhbMJaREwghbe0ijTYVYKZx8y6dk0iN0GeQoeAxhxEkjNxxDgPLHsKAYJPokfplMLg16IntoL9yzYSOb4h2Z+1f+iaxhPKUy3uzWMuQ8a1fWmCSQ8zUHZvmJl1anYha6L0OnjfJam8tfhskyZCim+RZoHivyQV99jF3hR00NlL9pUtaSUOb1lYp+xbyyiLoPdWxWPulH7HBBcW25Wi2XksLiNycTeKMl0ZO4+h1i+sZS/CLQyDW+KV5pqZnCydcxDxvrr+1yiOTCXPK2DSDWd4IYRoXg3kmSHGm2ghYyhcZrMx17lGaOpJFEfCObDqb2OOir3wTq+s37pPf4RMpH4nrPyiSkFXFfe+XSsALJZGiIQA4eNnYi624vQvXzV12uR7d80Em5tUNeu+qd7uiuZzL3OqlDv9PWc36sR+raqVf9Cn9p+adKEvgm0eJiQi8BvTlZBwxUZflylCX0tqHdKRe7Qm4VartiPUj04nhzsXfj7sX3oh3mUZXtInp3Jcv31ddxfUIipeNSNm1b/YbWM/TI9Xnd4P49ucsdfGdsAgv9JsKF9aj45mNf6i+CP3j5MpPzOr6tV9P7d4eZvUxOXE3ykwNmd5RQVK2RnhrnjxXLz1706DDF8xFwq1u3LtOfhX/yqhdNy8c7Y17PYqoLPnY1/lOI1UX1+9lxr5rPgnUSfr8+/tOuEzg3hLwRAo/jYKbsbuSJEHKNv58J8ypdi0q0wxd7Ntm1e6u5vgseRRb/TajKGCQJATJn+5cGN/81hQXGBCnktkAB6kBQFaDuiCwGWQyyGLJyixCQHJBJLPza6zY0MLQQe3j2kezqrCMaBPOpDmCOCQ643nnscHCujaYCNaAOZLrseclOW5lmT1n3s3OcgGDoaQsqQMYig4QJE4ISpj7vQUecgSqQA3CpAEFFBAQDRgSPhXwY+TDyYWQhzmya7JuBfTewrzm7L0EMkmGoXcpQwZixmAchOu3oBWyBZ2QjyHXVKyfIKqdohZXyO0hbX33M6kVYJQmZIhA5Kg6qg+YgJyAAeOgYgqvMjnTlLBBME/wm2BJYIrcg2GZMKe857biW1j7X2IaM08LRd1VyED0JHYo+1kGSkx0qAskYA+LibEKoA8ExFR8jWHi/QDNjnF8d28iyYRwlxlFiPUrJkA9lH8kYSkDcgDrYAlSBNov4FIEwE1s7RYhB8ELwQvDC8MIEtOcHXcZMvQIVLDY27wZse+Hn5x/4LPt7
"""
data=base64.b64decode("".join(s.split()),validate=True)
assert len(data)==981
R,B,pairs=json.loads(zlib.decompress(data))
C=combinations
@lru_cache(None)
def sk(c,i):
    n=8+c
    p,f=(R,B)[c][i]
    p=sorted(p+[1<<x for x in range(n) if not any(t>>x&1 for t in p)])
    f=sorted(f+[1<<x|1<<y for x,y in C(range(n),2)
                if not any(t>>x&1 and t>>y&1 for t in p+f)])
    return p,f

@lru_cache(None)
def dom(c,i,cap):
    n=8+c;p,f=sk(c,i)
    X=np.arange(1<<n);bc=np.array([v.bit_count() for v in range(1<<n)],dtype=np.int16)
    g=lambda k:np.where(k>=2,3-k,0)
    k=[bc[X&m] for m in f];raw=bc+sum(g(z) for z in k)
    bound=[raw+h-3+sum(g(bc[X&m]+h) for m in p) for h in (0,1)]
    loss=[np.where(z>=2,z+1,0) for z in k]
    pats=[]
    def visit(j,used,F,Z,rk):
        if F and np.all(Z[rk]<=bound[0][rk]) and np.all(Z[1:]<=bound[1][1:]):
            pats.append((F,used))
        for z in range(j,len(f)):
            m=f[z]
            if not used&m and (used|m).bit_count()<=cap:
                visit(z+1,used|m,F|1<<z,Z+loss[z],rk&((X&~m)!=0))
    visit(0,0,0,np.zeros_like(bc),bc>=2)
    return pats
@lru_cache(None)
def autos(c,i):
    p,f=sk(c,i);n=8+c
    sig=[tuple(sorted((m in p,m.bit_count()) for m in p+f if m>>x&1)) for x in range(n)]
    G=[tuple(x for x in range(n) if sig[x]==v) for v in sorted(set(sig))]
    out=[]
    for A in product(*(permutations(a) for a in G)):
        im=[0]*n
        for g,perm in zip(G,A):
            for x,y in zip(g,perm):im[x]=y
        def image(m):return sum(1<<im[q] for q in range(n) if m>>q&1)
        if im!=list(range(n)) and all(image(m) in p for m in p) and all(image(m) in f for m in f):
            out.append(im)
    return out
def record(i,j):
    ids=(i,j);t=[i,j]
    for c in (0,1):
        p,f=sk(c,ids[c]);t.extend((len(p),len(f),*p,*f))
    for c in (0,1):
        n=8+c;p,f=sk(c,ids[c])
        for x in range(n):
            D=dom(1-c,ids[1-c],17-n-sum(m>>x&1 for m in f))
            t.append(len(D))
            for a,b in D:t.extend((a,b))
        A=autos(c,ids[c]);t.append(len(A))
        for im in A:t.extend(im)
    return " ".join(map(str,t))+"\n"

src=r'''
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
struct Row{
 U w[13]{};
 void flip(int j){w[j>>6]^=U(1)<<(j&63);}
 void add(const Row&r){for(int i=0;i<13;i++)w[i]^=r.w[i];}
};
Row piv[817];bool occ[817];vector<int> history;
bool put(Row r){
 for(int i=12;i>=0;i--)while(r.w[i]){
  int h=64*i+63-countl_zero(r.w[i]);if(!h)return false;
  if(!occ[h]){occ[h]=true;piv[h]=r;history.push_back(h);return true;}
  r.add(piv[h]);
 }
 return true;
}
void undo(size_t s){while(history.size()>s){occ[history.back()]=false;history.pop_back();}}
struct Flat{int m,c;};
struct Pat{U L;int cells;};
struct Aut{int fp;U fl;array<int,17> im;};
vector<Flat>F; vector<int>P;
vector<Pat> pats[17];vector<Aut> group[2];
int off[2],nl[2],frozen[2],owner[64],foreign[17],ids[18][18][18],ir,ib;
U chosen,required[17],nodes,contrad,leaves;
vector<array<vector<Row>,17>> rules;
bool timeoutFlag;chrono::steady_clock::time_point deadline;
vector<int> bits(U m){vector<int>T;while(m){T.push_back(countr_zero(m));m&=m-1;}return T;}
void br(Row&r,int a,int b,int c){
 int v=ids[a][b][c];if(!v)abort();
 if(v<0)r.flip(0);r.flip(abs(v));
}
int side(int c){return c?255:((1<<17)-256);}
void equations(vector<Row>&V,int m,int ref,int outside){
 // For two pairs in one rank-two flat, their determinant signs have
 // constant ratio across all elements outside the flat. This follows
 // from the two-nonzero-term GP relations (use overlapping pairs first).
 auto T=bits(m);
 for(size_t h=0;h<T.size();h++)for(size_t k=h+1;k<T.size();k++){
  if(!h && k==1)continue;
  Row r;br(r,T[0],T[1],ref);br(r,T[h],T[k],ref);
  for(int q:bits(outside&~(1<<ref))){
   Row z=r;br(z,T[0],T[1],q);br(z,T[h],T[k],q);V.push_back(z);
  }
 }
}
bool ready(){
 constexpr int ALL=(1<<18)-1;vector<Row>V;
 for(int m:P){int out=ALL^m;equations(V,m,countr_zero((unsigned)out),out);}
 for(auto L:F)equations(V,L.m,17,side(1-L.c)&~L.m);
 for(auto&r:V)if(!put(r))return false;
 rules.clear();rules.resize(F.size());
 for(size_t l=0;l<F.size();l++)for(int x:bits(side(F[l].c))){
  int m=F[l].m|(1<<x);V.clear();equations(V,m,17,ALL^m);
  auto&out=rules[l][x];size_t s=history.size();bool ok=true;
  for(auto&r:V)if(!put(r)){ok=false;break;}
  if(ok)for(size_t z=s;z<history.size();z++)out.push_back(piv[history[z]]);
  else{Row r;r.flip(0);out.push_back(r);}
  undo(s);
 }
 return true;
}
void visit(int depth){
 if(timeoutFlag)return;
 if((++nodes&255)==0 && chrono::steady_clock::now()>deadline){timeoutFlag=true;return;}
 if(depth==(int)F.size()){
  leaves++;cout<<"L "<<ir<<" "<<ib;
  for(size_t l=0;l<F.size();l++)cout<<" "<<owner[l];
  cout<<"\n";return;
 }
 int dom[64]{},force[64];fill(force,force+F.size(),(1<<17)-1);
 for(int x=0;x<17;x++){
  U any=0,all=~U(0);bool ok=false;
  for(auto p:pats[x])if((p.L&chosen)==required[x] && !(p.cells&foreign[x])){
   ok=true;any|=p.L;all&=p.L;
  }
  if(!ok)return;
  for(U m=any&~chosen;m;m&=m-1)dom[countr_zero(m)]|=1<<x;
  for(U m=all&~chosen;m;m&=m-1)force[countr_zero(m)]&=1<<x;
 }
 int best=-1,score=10000;
 for(int l=0;l<(int)F.size();l++)if(owner[l]<0){
  dom[l]&=force[l];if(!dom[l])return;
  int v=100*popcount((unsigned)dom[l])-popcount((unsigned)F[l].m);
  if(v<score){score=v;best=l;}
 }
 int l=best,c=1-F[l].c,T=F[l].m,D=dom[l];
 U af=chosen&(((U(1)<<nl[c])-1)<<off[c]);
 if(depth<12)for(auto&A:group[c])if(!(frozen[c]&~A.fp) && !(af&~A.fl)){
  int old=D;for(int x:bits(old))if(A.im[x]<x && (old>>A.im[x]&1))D&=~(1<<x);
 }
 U bit=U(1)<<l;
 for(int x:bits(D)){
  size_t s=history.size();bool ok=true;
  for(auto&r:rules[l][x])if(!put(r)){ok=false;contrad++;break;}
  if(ok){
   int saved=frozen[c];frozen[c]|=1<<x;owner[l]=x;chosen|=bit;required[x]|=bit;
   for(int y:bits(T))foreign[y]|=1<<x;
   visit(depth+1);
   for(int y:bits(T))foreign[y]^=1<<x;
   required[x]^=bit;chosen^=bit;owner[l]=-1;frozen[c]=saved;
  }
  undo(s);if(timeoutFlag)return;
 }
}
int main(int argc,char**argv){
 int nv=0;
 for(int a=0;a<18;a++)for(int b=a+1;b<18;b++)for(int c=b+1;c<18;c++){
  int x=++nv;ids[a][b][c]=ids[b][c][a]=ids[c][a][b]=x;
  ids[b][a][c]=ids[c][b][a]=ids[a][c][b]=-x;
 }
 while(cin>>ir>>ib){
  undo(0);F.clear();P.clear();
  for(int c=0;c<2;c++){
   int np,nf,m;cin>>np>>nf;off[c]=F.size();nl[c]=nf;
   while(np--){cin>>m;P.push_back((m<<(8*c))|(1<<17));}
   while(nf--){cin>>m;F.push_back({m<<(8*c),c});}
  }
  if(F.size()>=64)abort();
  for(int c=0;c<2;c++){
   for(int x=8*c;x<8*c+8+c;x++){
    int n,m;U v;cin>>n;pats[x].clear();
    while(n--){cin>>v>>m;pats[x].push_back({v<<off[1-c],m<<(8*(1-c))});}
   }
   int n;cin>>n;group[c].clear();
   while(n--){
    Aut A{};
    for(int x=8*c;x<8*c+8+c;x++){
     int z;cin>>z;A.im[x]=z+8*c;if(x==A.im[x])A.fp|=1<<x;
    }
    for(int l=off[c];l<off[c]+nl[c];l++){
     int m=0;for(int x:bits(F[l].m))m|=1<<A.im[x];
     if(m==F[l].m)A.fl|=U(1)<<l;
    }
    group[c].push_back(A);
   }
  }
  chosen=0;fill(owner,owner+64,-1);fill(foreign,foreign+17,0);
  fill(required,required+17,0);frozen[0]=frozen[1]=0;
  nodes=contrad=leaves=0;timeoutFlag=false;
  deadline=chrono::steady_clock::now()+chrono::milliseconds(atoi(argv[1]));
  if(ready())visit(0);
  cout<<"S "<<ir<<" "<<ib<<" "<<timeoutFlag<<" "<<nodes<<" "<<contrad<<" "<<leaves<<endl;
 }
}
'''

t0=time.monotonic()
with TemporaryDirectory() as d:
    p=Path(d)/"raw.cpp";exe=Path(d)/"raw";p.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++20","-O3",str(p),"-o",str(exe)],check=True)
    records={(i,j):record(i,j) for i,j,_ in pairs}
    status={ab:1 for ab in records};leaves={};stats={}
    for ms in (450,2400,10000):
        for ab in sorted(status):
            if not status[ab]:continue
            if time.monotonic()-t0>250:break
            rows=subprocess.run([str(exe),str(ms)],input=records[ab],capture_output=True,
                                text=True,check=True).stdout.splitlines()
            tag,i,j,q,n,c,v=rows[-1].split()
            assert tag=="S" and ab==(int(i),int(j)) and int(v)==len(rows)-1
            status[ab]=int(q);stats[ab]=(int(n),int(c))
            leaves[ab]=[list(map(int,row.split()[3:])) for row in rows[:-1]]
        print("ms",ms,"exhausted",len(status)-sum(status.values()),"/",len(status),
              "pairs with leaves",sum(bool(v) for v in leaves.values()),
              "raw parity leaves",sum(map(len,leaves.values())),"elapsed",round(time.monotonic()-t0,1),flush=True)
        if not any(status.values()) or time.monotonic()-t0>250:break
    print("Interrupted",sorted(k for k,v in status.items() if v))
    print("Totals nodes / parity contradictions",*[sum(v[k] for v in stats.values()) for k in (0,1)])
    out=[[R[i],B[j],v] for (i,j),v in sorted(leaves.items()) if v]
    if out:print("First explicit raw-parity leaf (not an orientation)",out[0][:2],out[0][2][0])
    # Hex with length and CRC: easy to carry verbatim; no padding ambiguity.
    buf=zlib.compress(json.dumps(out,separators=(",",":")).encode(),9)
    print("Leaf package: compressed bytes / CRC32",len(buf),hex(zlib.crc32(buf)))
    if len(buf)<=12000:
        for i in range(0,len(buf),80):print(f"{i:04x}",buf[i:i+80].hex())
    else:
        print("Leaves per pair",[(ab,len(v)) for ab,v in leaves.items() if v])
```
