```python
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
from functools import lru_cache
import ctypes as ct, gzip, json, shutil, subprocess, tempfile, time
import numpy as np

start = time.monotonic()
tmp = Path(tempfile.mkdtemp(prefix="p8-audit-"))
# Independent move kernel: construct the ordinary cop-multiset graph by
# Cartesian products, not the five factored intersection layers used earlier.
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;using B=vector<U>;using C=array<int,5>;
struct H{size_t operator()(B const& b)const{U h=7;for(U x:b)h=(h^(x+(h>>23)))*0xbf58476d1ce4e5b9ULL;return h^(h>>31);}};
int key(C c){int v=0;for(int x:c)v=16*v+x;return v;}
int sizeb(B const& b){int k=0;for(U x:b)k+=__builtin_popcountll(x);return k;}
bool has(B const& b,int i){return b[i/64]>>(i%64)&1;}
void sb(B& b,int i){b[i/64]|=U(1)<<(i%64);}
template<class F> void each(B const& b,F f){for(int w=0;w<int(b.size());w++){U q=b[w];while(q){int j=__builtin_ctzll(q);q&=q-1;f(64*w+j);}}}
extern "C" const char* solve(int* A,int* types,int nt,int* ru,int nr,int* req,int strength){
 static string result;ostringstream out;
 const int n=13,N=n+nt,W=(N+63)/64;B all(W,~U(0));if(N%64)all.back()=(U(1)<<(N%64))-1;
 vector<int> id(8192,-1),label(N);for(int i=0;i<n;i++)label[i]=i;
 for(int k=0;k<nt;k++){id[types[k]]=13+k;label[13+k]=13+types[k];}
 vector<B> edge(N,B(W)),co(N,B(W));unordered_map<int,pair<vector<int>,B>> group;int last=-1;
 for(int k=0;k<nr;k++){int u=ru[4*k],x=ru[4*k+1],y=ru[4*k+2],z=ru[4*k+3];if(!strength&&!z)continue;
  if(u!=last){group.clear();last=u;}
  for(int h:{x,y})if(!group.count(h)){auto &g=group[h];g.second.assign(W,0);int f=8191^u;
   for(int s=f;;s=(s-1)&f){int i=id[s|h];if(i>=0){g.first.push_back(i);sb(g.second,i);}if(!s)break;}}
  auto &M=z?edge:co;auto &b=group[y].second;for(int i:group[x].first)for(int w=0;w<W;w++)M[i][w]|=b[w];}
 vector<vector<int>> next(n);
 for(int i=0;i<n;i++){for(int j=0;j<n;j++)if(i==j||((A[i]>>j)&1)){next[i].push_back(j);sb(edge[i],j);}
  for(int k=0;k<nt;k++)if((types[k]>>i)&1)sb(edge[i],n+k);}
 for(int i=n;i<N;i++){for(int w=0;w<W;w++){co[i][w]=all[w]&~(co[i][w]&edge[i][w]);edge[i][w]=all[w]&~edge[i][w];}
  edge[i][0]=(edge[i][0]&~U(8191))|unsigned(types[i-n]);sb(edge[i],i);sb(co[i],i);}
 vector<C> rows;C c{},v{};vector<int> index(1<<20,-1);
 function<void(int)> gen=[&](int j){if(j==5){index[key(c)]=rows.size();rows.push_back(c);return;}
  for(int x=j?c[j-1]:0;x<n;x++){c[j]=x;gen(j+1);}};gen(0);
 int nc=rows.size();vector<vector<short>> D(nc);vector<int> stamp(nc,-1);
 for(int i=0;i<nc;i++){auto src=rows[i];function<void(int)> g=[&](int j){if(j==5){auto b=v;sort(b.begin(),b.end());
    int d=index[key(b)];if(stamp[d]!=i){D[i].push_back(d);stamp[d]=i;}return;}
   for(int x:next[src[j]]){v[j]=x;g(j+1);}};g(0);}
 vector<int> roots(7),rr(7);for(int h=0;h<7;h++){copy(req+6*h,req+6*h+5,c.begin());roots[h]=index[key(c)];rr[h]=req[6*h+5];}
 B allowed=all;int phase=0;
 while(true){
  vector<B> safe(nc,allowed);for(int i=0;i<nc;i++)for(int x:rows[i])for(int w=0;w<W;w++)safe[i][w]&=~edge[x][w];
  vector<vector<B>> hist={safe};vector<vector<int>> RH;
  unordered_map<B,int,H> reachid;vector<B> reach;unordered_map<B,int,H> from;
  while(true){auto &S=hist.back();vector<int> R;
   for(auto &s:S){auto it=from.find(s);if(it==from.end()){B b(W);
      each(s,[&](int i){auto &a=edge[i];for(int w=0;w<W;w++)b[w]|=a[w];});
      auto p=reachid.emplace(b,int(reach.size()));if(p.second)reach.push_back(move(b));it=from.emplace(s,p.first->second).first;}
    R.push_back(it->second);}
   RH.push_back(R);vector<B> T=S;vector<int> seen(reach.size(),-1);bool changed=false;
   for(int i=0;i<nc;i++){auto &b=T[i];for(int d:D[i]){int k=R[d];if(seen[k]==i)continue;seen[k]=i;
      auto &a=reach[k];for(int w=0;w<W;w++)b[w]&=a[w];}
    changed|=(b!=S[i]);}
   if(!changed)break;hist.push_back(move(T));}
  auto &S=hist.back();int lost=0,shortest=100000,h0=-1;long long total=0;for(auto &b:S)total+=sizeb(b);
  for(int h=0;h<7;h++)if(!has(S[roots[h]],rr[h])){lost|=1<<h;int j=0;while(has(hist[j][roots[h]],rr[h]))j++;
    if(j<shortest){shortest=j;h0=h;}}
  out<<"F "<<phase<<" "<<sizeb(allowed)-n<<" "<<hist.size()-1<<" "<<total<<" "<<lost<<"\n";
  if(lost){unordered_set<U> visited;
   function<void(int,int)> prove=[&](int row,int r){U k=(U(row)<<32)|unsigned(r);if(!visited.insert(k).second)return;
    int j=0;while(has(hist[j][row],r))j++;int best=100000,d0=-1;B kids;
    for(int d:D[row])if(!has(reach[RH[j-1][d]],r)){B b=safe[d];for(int w=0;w<W;w++)b[w]&=edge[r][w];
      int nk=sizeb(b);if(nk<best){best=nk;d0=d;kids=move(b);if(!best)break;}}
    if(d0<0)throw logic_error("no move");out<<"P "<<j;for(int x:rows[row])out<<" "<<x;out<<" "<<label[r];
    for(int x:rows[d0])out<<" "<<x;out<<"\n";each(kids,[&](int i){prove(d0,i);});};
   out<<"L "<<h0<<"\n";prove(roots[h0],rr[h0]);break;}
  if(!strength)break;
  unordered_set<B,H> seen;struct Dom{int h,d;B b;};vector<Dom> ds;
  for(int h=0;h<7;h++)for(int d:D[roots[h]]){B b=S[d];for(int w=0;w<W;w++)b[w]&=edge[rr[h]][w];
    if(!(b[0]&8191)&&seen.insert(b).second)ds.push_back({h,d,move(b)});}
  sort(ds.begin(),ds.end(),[](auto const& a,auto const& b){return sizeb(a.b)<sizeb(b.b);});
  B rem=allowed;for(auto &d:ds){B sup(W);each(d.b,[&](int i){for(int w=0;w<W;w++)sup[w]|=co[i][w];});
   B del(W);for(int w=0;w<W;w++){del[w]=rem[w]&~sup[w];rem[w]&=sup[w];}
   if(sizeb(del)){out<<"E "<<d.h;for(int x:rows[d.d])out<<" "<<x;out<<" :";
      each(del,[&](int i){out<<" "<<label[i]-13;});out<<"\n";}}
  if(rem==allowed)break;allowed=move(rem);phase++;
 }
 result=out.str();return result.c_str();
}
'''
(tmp/"d.cpp").write_text(cpp)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-fPIC","-shared",str(tmp/"d.cpp"),"-o",str(tmp/"d.so")],check=True)
solve=ct.CDLL(str(tmp/"d.so")).solve
ip=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
solve.argtypes=[ip,ip,ct.c_int,ip,ct.c_int,ip,ct.c_int];solve.restype=ct.c_char_p
def arr(x):return np.ascontiguousarray(x,dtype=np.int32)
def bits(s):
    while s:
        b=s&-s;yield b.bit_length()-1;s^=b
def mask(seq):
    s=0
    for x in seq:s|=1<<x
    return s
pairs=tuple(combinations(range(5),2))
def seed(m):
    A=[0]*12
    for x,y in ([(i,i+1) for i in range(6)]+[(i,i+7) for i in range(5)]+[(6,i+7) for i in range(5)]
                +[(7+x,7+y) for j,(x,y) in enumerate(pairs) if m>>j&1]):
        A[x]|=1<<y;A[y]|=1<<x
    return tuple(A)
def ext(A,t):return tuple(a|(((t>>i)&1)<<len(A)) for i,a in enumerate(A))+(t,)
def check(A,p):
    return len(p)==len(set(p))==8 and all(bool(A[p[i]]>>p[j]&1)==(j==i+1) for i in range(8) for j in range(i+1,8))
def path(A):
    def dfs(p,avail):
        if len(p)==8:return p
        a=A[p[-1]]
        for x in bits(avail&a):
            z=dfs(p+(x,),avail&~a)
            if z:return z
    for i in range(len(A)):
        z=dfs((i,),((1<<len(A))-1)^(1<<i))
        if z:
            assert check(A,z)
            return z

def rules(A,k):
    n=len(A)
    for s in combinations(range(n),8-k):
        U=mask(s);left=U;ends=0
        for v in s:
            d=(A[v]&U).bit_count()
            if d>2:break
            if d<2:ends|=1<<v
        else:
            f=[]
            while left&ends:
                p=[];v=next(bits(left&ends))
                while True:
                    p.append(v);left^=1<<v
                    if not left&A[v]:break
                    v=next(bits(left&A[v]))
                f.append(tuple(p))
            if left or len(f)>k+1:continue
            seen=set()
            for ordered in permutations(f):
                for pp in product(*[(p,) if len(p)==1 else (p,p[::-1]) for p in ordered]):
                    for gaps in combinations_with_replacement(range(len(f)+1),k):
                        if any(h not in gaps for h in range(1,len(f))):continue
                        p=tuple(v for h in range(len(f)+1) for v in
                                tuple(n+i for i,g in enumerate(gaps) if g==h)+(pp[h] if h<len(f) else ()))
                        def pat(v):return mask(y for i,y in enumerate(p) if y<n and abs(i-p.index(v))==1)
                        x=pat(n);y=pat(n+1) if k==2 else 0
                        z=int(k==2 and abs(p.index(n)-p.index(n+1))==1)
                        rule=(U,x,y,z)
                        if rule in seen:continue
                        seen.add(rule)
                        assert check(ext(ext(A,x),y|(z<<n)) if k==2 else ext(A,x),p)
                        yield rule,p

@lru_cache(None)
def single(A):
    full=(1<<len(A))-1;bad=[None]*(full+1)
    for (U,x,y,z),p in rules(A,1):
        f=full^U;s=f
        while True:
            bad[x|s]=p
            if not s:break
            s=(s-1)&f
    return bad
req=[(tuple(range(5)),6)]+[(tuple(j for j in range(6) if j!=h),h+7) for h in range(5)]
def smallest(A):
    b=single(A);nb=[a|1<<j for j,a in enumerate(A)]
    F=np.array([p is None for p in b],dtype=np.int32)
    for j in range(12):
        k=1<<j;f=F.reshape(-1,2*k);f[:,k:]+=f[:,:k]
    opts=[];best=8192
    for h,(C,r) in enumerate(req):
        used=set()
        for mv in product(*(tuple(bits(nb[x])) for x in C)):
            D=tuple(sorted(mv))
            if D in used:continue
            used.add(D);V=mask(D);guard=0
            for x in D:guard|=nb[x]
            if nb[r]&~guard:continue
            free=4095^V;q=int(F[free]-F[free&~(1<<r)])
            if q>best:continue
            if q<best:opts=[];best=q
            opts.append((r,D,C,mv,h))
    return sorted(opts)

def native(m,choice,t,strong):
    r,D,C,mv,h=choice;A=ext(seed(m),t);b=single(A)
    rr=list(rules(A,2));ts=[i for i,p in enumerate(b) if p is None]
    Q=req+[(D,12)]
    text=solve(arr(A),arr(ts),len(ts),arr([u for u,p in rr]),len(rr),arr([list(c)+[v] for c,v in Q]),strong).decode()
    lines=text.splitlines()
    F=[tuple(map(int,l.split()[1:])) for l in lines if l.startswith("F ")]
    P=[tuple(map(int,l.split()[1:])) for l in lines if l.startswith("P ")]
    L=[int(l.split()[1]) for l in lines if l.startswith("L ")]
    if not L:return F,None
    reachable={};paths={};excluded=set()
    for l in lines:
        if l.startswith("E "):excluded.update(map(int,l.split(":")[1].split()))
    # Verify the exported strategy using legal labelled assignments and direct
    # induced-path DFS for every missing safe reply, not the forest enumerator.
    # For strengthened proofs this verifies the final phase conditional on
    # its deletions; the exported E rows specify the preceding support tests.
    dag={(tuple(v[1:6]),v[6]):(v[0],tuple(v[7:])) for v in P}
    @lru_cache(None)
    def single_path(v):return path(ext(A,v))
    @lru_cache(None)
    def pair_path(u,v):return path(ext(ext(A,u),v|(1<<13)))
    for (c,v),(rank,d) in dag.items():
        legal=next(a for a in permutations(d) if all(x==y or A[x]>>y&1 for x,y in zip(c,a)))
        V=mask(d);guard=V
        for x in d:guard|=A[x]
        kids=[]
        for x in range(13):
            if guard>>x&1:continue
            if (v<13 and (v==x or A[v]>>x&1)) or (v>=13 and (v-13)>>x&1):kids.append(x)
        s=8191^V;u=s
        while True:
            if u not in excluded and (v>=13 or u>>v&1):
                p=single_path(u)
                if p:paths[(u,)]=p
                elif v>=13 and u!=v-13 and (p:=pair_path(v-13,u)):paths[(v-13,u)]=p
                else:kids.append(13+u)
            if not u:break
            u=(u-1)&s
        assert all((d,x) in dag and dag[d,x][0]<rank for x in kids)
        reachable[c,v]=(rank,legal,kids)
    assert Q[L[0]] in dag
    rec=dict(m=m,t=t,root=choice,phases=F,required_loss=L[0],trace=text,
             strategy=[[c,v,*z] for (c,v),z in reachable.items()],
             reply_path_certificates=[[list(k),p] for k,p in paths.items()])
    with gzip.open(tmp/f"{m}-{t}-{mask(D)}.json.gz","wt") as f:json.dump(rec,f,separators=(",",":"))
    return F,(L[0],len(dag),len(paths),[(c,v,rank,mv,kids) for (c,v),(rank,mv,kids) in reachable.items()])

for m in (267,571):
    A=seed(m);opts=smallest(A);seen=set();opts2=[]
    for o in opts:
        r,D,C,mv,h=o
        ts=tuple(t for t,p in enumerate(single(A)) if p is None and t>>r&1 and not t&mask(D))
        if (D,ts) not in seen:seen.add((D,ts));opts2.append((o,ts))
    print("MASK",m,"distinct minimum (destination, domain) choices",len(opts2),flush=True)
    closed=False
    for strong in (0,1):
        if closed:break
        for o,ts in opts2:
            if time.monotonic()-start>225:break
            results=[]
            for t in ts:
                F,p=native(m,o,t,strong);results.append((t,F,p))
            print("MOVE",m,o,"strength",strong,"branches",
                  [(t,F,cert[:3] if cert else None) for t,F,cert in results],flush=True)
            if all(p is not None for t,F,p in results):
                closed=True
                for t,F,cert in results:
                    if cert[1]<=12:print("VERIFIED DAG",m,t,cert[3],flush=True)
                break
    print("Independently closed",m,closed,"seconds",round(time.monotonic()-start,1),flush=True)
```
