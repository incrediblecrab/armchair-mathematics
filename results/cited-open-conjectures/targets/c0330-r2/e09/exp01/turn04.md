```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter, defaultdict
from itertools import combinations
import subprocess

# Self-contained: no files from earlier runs are needed.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;
int pc(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
int R,L,fixedE,baseE,cap,best,idx[17][17],cv[136],dv[136],cei[16],dei[30];
U A[17],ends[136],full,B,bestB,bestD;
vector<int>P,start;
struct Core{U b;int cost;};
vector<Core> cores;
struct Sub{U core=0,vars=0;int n=0,f[4]={};};
vector<Sub> sets8;
void setup(){
 L=13-R;start.clear();fill(A,A+17,0);
 auto edge=[](int u,int v){A[u]|=1u<<v;A[v]|=1u<<u;};
 int i=0;
 for(int h:P){
  start.push_back(i);for(int j=1;j<abs(h);j++)edge(i,i+j);
  if(h==-3)edge(i+1,i+2);i+=abs(h);
 }
 assert(i==L);
 for(int j=L;j<L+4;j++)for(int k=0;k<j;k++)edge(k,j);
 fixedE=0;int nc=0,t=0;
 for(int u=0;u<17;u++)for(int v=u+1;v<17;v++,t++){
  idx[u][v]=t;ends[t]=(1u<<u)|(1u<<v);cv[t]=dv[t]=-1;
  fixedE+=(A[u]>>v)&1;
  if(u>=L&&v>=L+4){cv[t]=nc;cei[nc++]=t;}
  if(u<L&&v>=L+4){dv[t]=R*u+v-L-4;dei[dv[t]]=t;}
 }
 full=(1u<<(R*L))-1;cores.clear();set<U>seen;
 for(U b=0;b<(1u<<nc);b++){
  int c[4]={},x[3]={};U z=0;
  for(U m=b;m;m&=m-1){
   U uv=ends[cei[lb(m)]];int u=lb(uv),v=lb(uv&(uv-1));
   if(u<L+4){c[u-L]|=1<<(v-L-4);x[v-L-4]++;}
   else z|=1u<<(3*(u-L-4)+v-L-4);
  }
  if(!is_sorted(c,c+4)||c[3]==(1<<R)-1||*max_element(x,x+R)==4)continue;
  U canon=~0u;int pi[]={0,1,2};
  do{
   int w[4]={};U key=0;
   for(int a=0;a<4;a++)for(int j=0;j<R;j++)if(c[a]>>j&1)w[a]|=1<<pi[j];
   sort(w,w+4);for(int a:w)key=(key<<R)|a;key<<=9;
   for(int j=0;j<R;j++)for(int k=j+1;k<R;k++)if(z>>(3*j+k)&1)
    key|=1u<<(3*min(pi[j],pi[k])+max(pi[j],pi[k]));
   canon=min(canon,key);
  }while(next_permutation(pi,pi+R));
  if(seen.insert(canon).second)cores.push_back({b,pc(b)});
 }
 assert(cores.size()==(R==2?16:278));
 stable_sort(cores.begin(),cores.end(),[](Core a,Core b){return a.cost>b.cost;});
 sets8.clear();
 for(U S=255;S<(1u<<17);){
  Sub s;
  for(U m=S;m;m&=m-1)for(U n=m&(m-1);n;n&=n-1){
   int u=lb(m),v=lb(n),e=idx[u][v];
   if(cv[e]>=0)s.core|=1u<<cv[e];
   else if(dv[e]>=0)s.vars|=1u<<dv[e];
   else if(!(A[u]>>v&1)){if(s.n<4)s.f[s.n]=e;s.n++;}
  }
  if(s.n<=4)sets8.push_back(s);
  U a=S&-S,b=S+a;S=(((b^S)>>2)/a)|b;
 }
}
vector<U> terms[137]; // 136 = target already present; 0..135 = repair
void add(int color,U m){
 auto&v=terms[color];if(!m)v.assign(1,0);else if(v.empty()||v.front())v.push_back(m);
}
void emit(int color,U required,U left,int f[],int k,int budget){
 // Missing graph on an eight-set must fit inside complement(P4) = P4.
 if(k==3){
  U a=ends[f[0]],b=ends[f[1]],c=ends[f[2]];
  if(pc(required)<=budget&&pc(a|b|c)==4&&!(a&b&c))add(color,required);
  return;
 }
 if(pc(required)>budget+3-k)return;
 if(pc(required)<=budget)add(color,required);
 for(;left;left&=left-1){
  f[k]=dei[lb(left)];
  emit(color,required^(left&-left),left&(left-1),f,k+1,budget);
 }
}
struct Hash{
 size_t operator()(uint64_t x)const{x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;
 x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
};
struct Node{int v,lo,hi,need;};
vector<Node> nd;
unordered_map<uint64_t,int,Hash> uniq,oc;
int node(int v,int lo,int hi){
 if(lo==hi)return lo;
 assert(lo<(1<<28)&&hi<(1<<28));
 uint64_t k=(uint64_t(v)<<56)|(uint64_t(lo)<<28)|hi;
 auto [it,ok]=uniq.emplace(k,nd.size());
 if(ok)nd.push_back({v,lo,hi,min(nd[lo].need,1+nd[hi].need)});
 return it->second;
}
int Or(int a,int b){
 if(a==1||b==1)return 1;if(!a||a==b)return b;if(!b)return a;
 if(a>b)swap(a,b);
 uint64_t k=(uint64_t(a)<<32)|b;auto it=oc.find(k);if(it!=oc.end())return it->second;
 Node x=nd[a],y=nd[b];int v=min(x.v,y.v);
 int lo=Or(x.v==v?x.lo:a,y.v==v?y.lo:b);
 int hi=Or(x.v==v?x.hi:a,y.v==v?y.hi:b);
 int c=node(v,lo,hi);oc.emplace(k,c);return c;
}
int monomial(U m){
 int a=1;while(m){int i=31-__builtin_clz(m);a=node(i,0,a);m^=1u<<i;}return a;
}
int predicate(vector<U>&v){
 sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
 int a=0;for(U m:v)if(pc(m)<=cap){a=Or(a,monomial(m));if(a==1)break;}
 return a;
}
int outoforder(int i,int j,int len){
 int out=0;
 for(int a=1;a<(1<<len);a++){
  int tail=0;
  for(int k=len-1;k>=0;k--)
   tail=(a>>k&1)?node(j+k,1,tail):node(j+k,tail,0);
  for(int k=len-1;k>=0;k--)
   tail=(a>>k&1)?node(i+k,0,tail):node(i+k,tail,0);
  out=Or(out,tail);
 }return out;
}
struct State{int n=0,a[180],w[180];
 void push(int v,int weight){assert(n<180);a[n]=v;w[n++]=weight;}
};
void search(const State&s,int used,int gain,U chosen,U undec){
 State t;int slack=cap-used,v=32,maybe=0;
 for(int j=0;j<s.n;j++){
  int a=s.a[j],w=s.w[j];
  if(a==1){if(!w)return;gain+=w;continue;}
  if(!a||nd[a].need>slack)continue;
  t.push(a,w);maybe+=w;v=min(v,nd[a].v);
 }
 int extra=min(slack,pc(undec)),maxE=baseE+used+extra;
 if(maxE+gain+maybe<=best)return;
 if(!t.n||!slack){
  for(int j=0;j<t.n;j++){
   int a=t.a[j];while(a>1)a=nd[a].lo;
   if(a){if(!t.w[j])return;gain+=t.w[j];}
  }
  if(maxE+gain>best){
   best=maxE+gain;bestD=chosen;bestB=B;
   for(int j=0;j<extra;j++,undec&=undec-1)bestD|=undec&-undec;
  }return;
 }
 U bit=1u<<v;assert(undec&bit);undec^=bit;
 State hi=t,lo=t;
 for(int j=0;j<t.n;j++){
  Node z=nd[t.a[j]];if(z.v==v){hi.a[j]=z.hi;lo.a[j]=z.lo;}
 }
 search(hi,used+1,gain,chosen|bit,undec);
 search(lo,used,gain,chosen,undec);
}
void solve(Core core){
 B=core.b;baseE=fixedE+core.cost;cap=65-baseE;if(cap<0)return;
 for(auto&v:terms)v.clear();
 for(auto&s:sets8){
  U mis=s.core&~B;int n=s.n+pc(mis);if(n>4)continue;
  int f[4],g[4];copy_n(s.f,s.n,f);int z=s.n;
  for(;mis;mis&=mis-1)f[z++]=cei[lb(mis)];
  if(n<=3){copy_n(f,n,g);emit(136,s.vars,s.vars,g,n,cap+1);}
  for(int j=0;j<n;j++){
   if(!terms[f[j]].empty()&&!terms[f[j]][0])continue;
   int k=0;for(int u=0;u<n;u++)if(u!=j)g[k++]=f[u];
   emit(f[j],s.vars,s.vars,g,k,cap);
  }
 }
 auto &orig=terms[136];sort(orig.begin(),orig.end());
 orig.erase(unique(orig.begin(),orig.end()),orig.end());
 if(!orig.empty()&&!orig[0])return;
 for(U m:orig)for(U z=m;z;z&=z-1)add(dei[lb(z)],m^(z&-z));
 int possible=0;for(int j=0;j<136;j++)possible+=!terms[j].empty();
 if(65+possible<=best)return;
 uniq.clear();oc.clear();nd={{32,0,0,100},{32,1,1,0}};
 int forbid=predicate(orig);
 for(int v=0;v<L;v++)if(pc(A[v])==4+L-1)
  forbid=Or(forbid,monomial(((1u<<R)-1)<<(R*v)));
 if(forbid==1)return;
 State st;
 auto no=[&](int a){if(a)st.push(a,0);};
 no(forbid);
 map<int,int>w;
 for(int j=0;j<136;j++)if(!terms[j].empty())w[predicate(terms[j])]++;
 int gain=w[1];w.erase(0);w.erase(1);
 int ub=gain;for(auto [a,count]:w)ub+=count;
 if(65+ub<=best)return;
 if(!w.empty()||forbid)for(int j=0;j<(int)P.size();j++){
  int h=P[j],n=abs(h),i=start[j],leaf=(h==2||h==-3)?0:1;
  for(int k=leaf;k+1<n;k++)no(outoforder((i+k)*R,(i+k+1)*R,R));
  if(j&&P[j-1]==h&&n*R<=10)no(outoforder((i-n)*R,i*R,n*R));
 }
 for(auto [a,count]:w)st.push(a,count);
 search(st,0,gain,0,full);
}
void gen(int rem,const vector<int>&H,int k){
 if(!rem){
  setup();best=-1;for(auto c:cores)solve(c);
  printf("%d %d %u %u",R,136-best,bestB,bestD);
  for(int h:P)printf(" %d",h);puts("");fflush(stdout);return;
 }
 for(int j=k;j<(int)H.size();j++)if(abs(H[j])<=rem){
  P.push_back(H[j]);gen(rem-abs(H[j]),H,j);P.pop_back();
 }
}
int main(){
 for(R=2;R<=3;R++){
  vector<int>H={1,2,3,-3};for(int h=4;h<=13-R;h++)H.push_back(h);
  gen(13-R,H,0);
 }
}
'''
with TemporaryDirectory(prefix="linkscore-") as tmp:
    src,exe=Path(tmp)/"s.cpp",Path(tmp)/"s"
    src.write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    lines=subprocess.check_output([str(exe)],text=True,timeout=200).splitlines()

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def build(r,P,B,D):
    l=13-r
    A=[0]*17
    def add(i,j):
        A[i]|=1<<j
        A[j]|=1<<i
    v=0
    for h in P:
        for i in range(1,abs(h)):
            add(v,v+i)
        if h==-3:
            add(v+1,v+2)
        v+=abs(h)
    assert v==l
    cb=0
    for i,j in combinations(range(17),2):
        if l<=j<l+4:
            add(i,j)
        elif j>=l+4:
            if i>=l:
                if B>>cb&1:
                    add(i,j)
                cb+=1
            elif D>>(r*i+j-l-4)&1:
                add(i,j)
    return A

def copy(A):
    def go(C,later,common):
        if len(C)==4:
            for a in bits(common):
                for b in bits(A[a]&common):
                    for c in bits(A[b]&common&~(1<<a)):
                        d=A[c]&common&~((1<<a)|(1<<b))
                        if d:
                            return C,(a,b,c,next(bits(d)))
            return
        while later.bit_count()>=4-len(C):
            b=later&-later
            v=b.bit_length()-1
            later^=b
            cn=common&A[v]
            if cn.bit_count()>=4:
                w=go(C+(v,),later&A[v],cn)
                if w:
                    return w
    return go((),(1<<17)-1,(1<<17)-1)

def verify(A,r):
    l=13-r
    assert {v for v in range(17) if all(A[c]>>v&1 for c in range(l,l+4))}==set(range(l))
    e=sum(x.bit_count() for x in A)//2
    assert max(x.bit_count() for x in A)<16 and not copy(A) and e<=65
    holes,repairs=[],[]
    for u,v in combinations(range(17),2):
        if A[u]>>v&1:
            continue
        A[u]^=1<<v
        A[v]^=1<<u
        w=copy(A)
        if not w:
            holes.append((u,v))
        else:
            c,p=w
            req=[*combinations(c,2),*((i,j) for i in c for j in p),*zip(p,p[1:])]
            assert len(set(c+p))==8 and all(A[i]>>j&1 for i,j in req)
            assert any({i,j}=={u,v} for i,j in req)
            repairs.append((u,v,c,p))
        A[u]^=1<<v
        A[v]^=1<<u
    return e,holes,repairs

groups=defaultdict(lambda:defaultdict(list))
examples={}
for line in lines:
    r,fail,B,D,*P=map(int,line.split())
    P=tuple(P)
    key="X2" if r==2 else ("X3-small" if max(map(abs,P))<=3 else "X3-extra")
    A=build(r,P,B,D)
    e,holes,repairs=verify(A,r)
    assert len(holes)==fail,(r,P,e,fail,len(holes),B,D)
    name="".join("T" if h==-3 else ("A" if h==10 else "B" if h==11 else str(h)) for h in P)
    groups[key][fail].append(name)
    if key not in examples or fail<examples[key][0]:
        examples[key]=(fail,r,P,A,e,holes,repairs)
    if not fail:
        print("COUNTEREXAMPLE:",r,P,"edges",[(i,j) for i,j in combinations(range(17),2) if A[i]>>j&1],
              "certificate",repairs,flush=True)
for key in ["X2","X3-small","X3-extra"]:
    groups1=groups[key]
    print(key,"types",sum(map(len,groups1.values())))
    for d,ls in sorted(groups1.items()):
        print(d,":"," ".join(ls))
    fail,r,P,A,e,holes,repairs=examples[key]
    print("best example: P",P,"edges",e,"repairs",len(repairs),
          "X-neighborhoods",[list(bits(A[x])) for x in range(17-r,17)],"unrepaired",holes)
```
