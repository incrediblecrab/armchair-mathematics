```python
from itertools import combinations, permutations
from collections import Counter
import ctypes as ct
import os, shutil, subprocess, tempfile
import networkx as nx

# Delta=8, |R|=14: exhaust residuals with a connected hard 13-vertex
# parent. "Hard" throughout means exact unrestricted evasion of two cops.
src=r'''
#include <algorithm>
#include <vector>
#include <array>
using namespace std;
using G=vector<int>;
int pc(int s){return __builtin_popcount((unsigned)s);}
int ix(int s){return __builtin_ctz((unsigned)s);}
void edge(G&a,int i,int j){a[i]|=1<<j;a[j]|=1<<i;}
G grow(G a,int s){int n=a.size();a.push_back(s);for(;s;s&=s-1)a[ix(s)]|=1<<n;return a;}
G base(const G&r,const G&ss){int w=r.size();G a=r;a.resize(w+1+ss.size());for(int j=0;j<(int)ss.size();++j){edge(a,w,w+1+j);for(int s=ss[j];s;s&=s-1)edge(a,ix(s),w+1+j);}return a;}
G comps(const G&a,int s){G v;while(s){int u=s&-s,c=0;while(u){int b=u&-u;u-=b;c|=b;u|=a[ix(b)]&s&~c;}v.push_back(c);s&=~c;}return v;}
bool path(const G&l,const G&h,int i,int f,int k){int s=l[i]&~f;if(k==1)return s;for(;s;s&=s-1)if(path(l,h,ix(s),f|h[i]|(1<<i),k-1))return true;return false;}
bool p6(const G&l,const G&h){for(int i=0;i<(int)l.size();++i)if(path(l,h,i,1<<i,5))return true;return false;}
vector<char> rows(const G&a,bool pendant){
 int n=a.size(),F=(1<<n)-1;vector<char> ok(F+1,1);
 for(int z=1;z<=F;++z){int k=pc(z);if(k!=5&&!(pendant&&k==4))continue;
 int ds=0;bool valid=true;for(int s=z;s;s&=s-1){int d=pc(a[ix(s)]&z);if(d>2){valid=false;break;}ds+=d;}
 if(!valid||(k==4?ds!=6:(ds!=6&&ds!=8)))continue;
 G cs=comps(a,z);if(cs.size()>(k==4?1u:2u))continue;int ends[2]={};
 for(int i=0;i<(int)cs.size();++i)for(int s=cs[i];s;s&=s-1)if(pc(a[ix(s)]&cs[i])<=1)ends[i]|=s&-s;
 auto reject=[&](int p){int free=F^z,s=free;for(;;){ok[p|s]=0;if(!s)break;s=(s-1)&free;}};
 for(int x=ends[0];x;x&=x-1)if(cs.size()==1)reject(x&-x);else for(int y=ends[1];y;y&=y-1)reject((x&-x)|(y&-y));
 }return ok;
}
bool trap(const G&l,const G&h,int U,int k){
 int n=l.size(),size=1;for(int z=0;z<k;++z)size*=n;
 G cl(n),ch(n),T(size),Q(size),I(size);
 for(int i=0;i<n;++i){cl[i]=l[i]|(1<<i);ch[i]=h[i]|(1<<i);}
 for(int i=0;i<size;++i){int u=U,t=i;for(int z=0;z<k;++z,t/=n)u&=~cl[t%n];if(!(T[i]=u))return false;}
 for(;;){
 for(int i=0;i<size;++i){int u=0;for(int s=T[i];s;s&=s-1)u|=ch[ix(s)];Q[i]=u&U;}
 for(int z=0,stride=1;z<k;++z,stride*=n){
 for(int a=0;a<size;a+=n*stride)for(int b=0;b<stride;++b)
 for(int t=0;t<n;++t){int u=U;for(int s=cl[t];s;s&=s-1)u&=Q[a+b+ix(s)*stride];I[a+b+t*stride]=u;}Q.swap(I);}
 bool change=false;for(int i=0;i<size;++i){int u=Q[i]&T[i];if(!u)return false;change|=T[i]!=u;T[i]=u;}if(!change)return true;
 }
}
extern "C" int getrows(int n,const int* a,int cap,int mode,int*out){
 G r(a,a+n);auto ok=rows(r,mode==2);int F=(1<<n)-1,allow=0,count=0;
 for(int i=0;i<n;++i){if(pc(a[i])>cap)return 0;if(pc(a[i])<cap)allow|=1<<i;}
 for(int s=0;s<=F;++s)if(ok[s]&&!(s&~allow)&&pc(s)+(mode==2)<=cap){
 G g=grow(r,s);
 if(mode==0 || (s && (mode==2 || comps(g,(F<<1)|1).size()==1) && trap(g,g,mode==2?F:((F<<1)|1),2)))out[count++]=s;
 }return count;
}
long long cs[12];
int w,d,n,full;
G r,S,ids,degree,extdegree;
vector<G> opt;
G candidate;
void check(G l,G h){
 for(int i=0;i<n;++i)if(pc(l[i])==d)for(int s=h[i]&~l[i];s;s&=s-1){h[i]&=~(s&-s);h[ix(s)]&=~(1<<i);}
 G work;for(int i=0;i<n;++i)for(int c:comps(h,full&~(l[i]|(1<<i))))if(c&~(h[i]|(1<<i))){
 if(pc(c)<10){++cs[3];return;}work.push_back(c);}
 for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(i!=j&&!(h[i]&~(l[j]|(1<<j)|(1<<i)))){++cs[4];return;}
 if(p6(l,h)){++cs[5];return;}
 sort(work.begin(),work.end());work.erase(unique(work.begin(),work.end()),work.end());
 for(int c:work)if(!trap(l,h,c,2)){++cs[6];return;}
 int best=-1,x=-1,y=-1;for(int i=w+1;i<n;++i)for(int s=h[i]&~l[i];s;s&=s-1){int j=ix(s),v=pc(l[i])+pc(l[j]);if(i<j&&v>best){best=v;x=i;y=j;}}
 if(x!=-1){++cs[7];G a=l;edge(a,x,y);check(a,h);h[x]&=~(1<<y);h[y]&=~(1<<x);check(l,h);return;}
 ++cs[8];if(trap(l,l,full,3)){++cs[9];candidate=l;}
}
void rec(int lo){
 if((int)ids.size()==d){++cs[2];G ss;for(int i:ids)ss.push_back(S[i]);G l=base(r,ss),h=l;
 for(int i=0;i<d;++i)for(int j=0;j<i;++j){int o=opt[ids[i]][ids[j]];if(o&2)edge(h,w+1+i,w+1+j);if(o==2)edge(l,w+1+i,w+1+j);}
 check(l,h);return;}
 for(int i=lo;i<(int)S.size();++i){int s=S[i];bool ok=true;
 for(int b=s;b;b&=b-1)if(degree[ix(b)]>=d){ok=false;break;}if(!ok)continue;
 int need=1+pc(s);for(int j=0;j<(int)ids.size();++j){int o=opt[ids[j]][i];if(!o||(o==2&&extdegree[j]>=d)){ok=false;break;}need+=o==2;}if(!ok||need>d)continue;
 for(int b=s;b;b&=b-1)++degree[ix(b)];
 for(int j=0;j<(int)ids.size();++j)extdegree[j]+=opt[ids[j]][i]==2;
 ids.push_back(i);extdegree.push_back(need);rec(i);extdegree.pop_back();ids.pop_back();
 for(int j=0;j<(int)ids.size();++j)extdegree[j]-=opt[ids[j]][i]==2;
 for(int b=s;b;b&=b-1)--degree[ix(b)];
 }
}
extern "C" void profiles(int W,const int*a,int D,int num,const int*b,long long*out,int*cand){
 w=W;d=D;n=w+d+1;full=(1<<n)-1;r=G(a,a+w);S=G(b,b+num);fill(cs,cs+12,0);candidate.clear();
 degree.clear();for(int z:r)degree.push_back(pc(z));
 bool impossible=false;for(int z=1;z<(1<<w);++z){int m=100,c=0;for(int s:S)m=min(m,pc(z&s));for(int s=z;s;s&=s-1)c+=d-degree[ix(s)];
 if(m*d>c){impossible=true;break;}}
 if(impossible)++cs[0];else{++cs[1];opt.assign(num,G(num));for(int i=0;i<num;++i)for(int j=0;j<=i;++j){
 G a=base(r,{S[i],S[j]});int o=0;for(int e=0;e<2;++e){if(e)edge(a,w+1,w+2);
 if(all_of(a.begin(),a.end(),[](int z){return pc(z)<=d;})&&!p6(a,a)&&trap(a,a,(1<<w)-1,2))o|=1<<e;}
 opt[i][j]=opt[j][i]=o;}rec(0);}
 copy(cs,cs+12,out);copy(candidate.begin(),candidate.end(),cand);
}
'''
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def grow(A,s):
    return tuple(a|(((s>>i)&1)<<len(A)) for i,a in enumerate(A))+(s,)
def graph(A):
    return nx.from_dict_of_lists({i:list(bits(a)) for i,a in enumerate(A)})
def key(A):
    labels=[a.bit_count() for a in A]
    for _ in range(2):
        tags=[(labels[i],tuple(sorted(labels[j] for j in bits(a)))) for i,a in enumerate(A)]
        if _==1: return tuple(sorted(tags))
        codes={t:i for i,t in enumerate(sorted(set(tags)))}
        labels=[codes[t] for t in tags]
class Reps:
    def __init__(self): self.b={};self.items=[]
    def add(self,A):
        k=key(A)
        b=self.b.setdefault(k,[])
        if b:
            g=graph(A)
            if any(nx.is_isomorphic(g,h) for h in b):return
        else:g=graph(A)
        b.append(g);self.items.append(A)

pairs=list(combinations(range(5),2))
P=tuple(sum(1<<j for j,b in enumerate(pairs) if set(a).isdisjoint(b)) for a in pairs)
M12=[
 (1442,2821,3210,1812,2472,3601,3968,597,91,234,109,118),
 (674,2309,1546,2196,808,3089,3968,1097,1106,85,484,106),
 (674,2309,1546,2196,808,3089,3968,1353,1234,85,484,106),
 (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118),
 (354,1541,2314,596,1320,2577,3081,3840,149,170,210,228)]
M13=[
 (1920,3680,3408,2224,5644,5386,4230,73,6181,6163,55,782,880),
 (2466,5381,6794,3348,4520,7697,8064,1109,603,356,234,109,118),
 (1442,4613,3082,4500,1576,6161,8064,2121,585,2386,85,740,106),
 (682,5509,6666,3349,4520,7697,8064,2131,602,357,106,236,118),
 (1450,4869,7178,2581,4904,7185,8064,1345,2259,1114,741,364,118),
 (1450,4869,7178,2709,4904,7185,8064,4169,2131,1114,613,364,246),
 (1458,6661,5386,2740,4873,7177,8064,73,2133,1114,613,362,118),
 (1826,2373,4618,1044,2344,4689,7202,7936,4243,2213,201,722,484),
 (866,3077,4618,1364,2600,5137,6153,7936,137,149,170,210,228)]
def arr(a):return (ct.c_int*len(a))(*a)

with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"r.cpp");so=os.path.join(td,"r.so")
    with open(path,"w") as f:f.write(src)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++17","-fPIC","-shared",path,"-o",so],check=True)
    lib=ct.CDLL(so)
    def rows(A,cap,mode):
        out=(ct.c_int*(1<<len(A)))()
        m=lib.getrows(len(A),arr(A),cap,mode,out)
        return out[:m]
    parents=Reps()
    first=Reps()
    for s in rows(P,10,0):first.add(grow(P,s))
    for B in first.items:
        for t in rows(B,10,1):parents.add(grow(B,t))
    # If the last added vertex is isolated, the final graph is disconnected;
    # if the first is isolated, a connected last step is still allowed.
    for A in M12:parents.add(A)
    assert len(parents.items)==15
    for N,cap in ((13,9),(14,8)):
        layer=Reps()
        for A in parents.items:
            for t in rows(A,cap,1):layer.add(grow(A,t))
        inherited=len(layer.items)
        if N==13:
            for A in M13:layer.add(A)
        print("order, cap, hard-parent classes, total supplied classes:",
              N,cap,inherited,len(layer.items),flush=True)
        parents=layer
    hist=Counter()
    total=Counter()
    fields=["capacity_certificate","need_pairs","forced_degree_feasible_multisets",
            "small_component","vertex_projection","forced_P6","clearable_component",
            "splits","unrestricted_three_cop_checks","counterexamples","unused1","unused2"]
    for A in parents.items:
        S=rows(A,8,2)
        hist[len(S)]+=1
        if not S:continue
        ledger=(ct.c_longlong*12)()
        cand=(ct.c_int*23)()
        lib.profiles(14,arr(A),8,len(S),arr(S),ledger,cand)
        total.update(dict(zip(fields,ledger)))
        if ledger[9]:print("CANDIDATE",list(cand),flush=True)
    print("Delta=8, |R|=14, hard-parent slice: viable row count -> residuals",
          sorted(hist.items()),"profile ledger",dict(total))
```
