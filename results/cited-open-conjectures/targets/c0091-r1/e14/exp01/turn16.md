```python
from pathlib import Path
import tempfile, subprocess, base64, zlib, itertools
from pysat.solvers import Solver
def unpack(s): return zlib.decompress(base64.b64decode(s)).decode()
gen=unpack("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")
search=unpack("eNqVVUtv2zgQvvtXsIcYZMQklu2khWm66B56KoIFNkAPAhPoQVu0rUclWZaVen/7zlDyY4tdLPZCieTwm/lmPg4HYZaWlW7ygpi0Ii9yPP30aTLmz9IdTT4+8W+SPjtPE/bwNBW70qQr8l3uwPJp+lb1C7+ZqpR+UfiH+Xf+bdGvfumXwJY/LsQA0UMTeS+KFzr3nhVPC7FLS7NKdUTKOCsqkusi2VU6gl3PHY9UfyqLNMWfhuN4YO+FrnZFSia3jXO4o4dFw8TRmmZ5bi2js010M3EoDAsZPUxOZnlordqz1dtbsDPbyqRveZaH2S6taAvGaLQN/tU2rFprNvhCIn2OMmbvX0grlllhp0ZOhVnIkTB3d6z1jJLxjTvm8YN0x6KHbAEDswhUk9yvgL4Y1JmJoCSmoux9QJZmu31LKSSQv/A7lwlY6h3EgB3PX0TsOMws0cSL1Xxko5B9XDETaBrItHAcgfkPIA4AIZciTRckfx9xl4/55Cii7B1P1AB+chTNWlZD1Le1Y0FzD1KqeO5h1iOmmEDftZKBOO5js9U01U311hXVr0yW0vw+0CuTUsbze51GlDFMH/HLUhcVTQspn6+pBeA9mD+LAKhd0+kIAMgpXj49WoKmgRPA6h+iN7Mcoq9v3bGDVRBnrQXKM43jKNlF/79iB1cPD6QlOsW4SgKeShNpjgwCE0U6JQCjC5MV7J58zQpSxRpVmpWm0iTIGhLGWVbqDggl0CEQP8ngEiUH4m+32R5uyAmnJH4aWcuLjzDbZruCRKYEWYZVB7YssgQ8VPEJsrMq72EbE+J7j8qbqiuhgkbnj8JgsnFhLUe8kZishwlfSqwyTizrc4kOcOown4pDp77DB9kMhzAu2clCg4UGC91ZaGsB44H5gOatbeqxqgeumeilsJZyaqVBLvXzvZE6o65h6l6mG5iOL9MtTCeXaQLTqcJ71FGvba0ppQblsGY4buy4tWOiRH8TQRw1tD71U36nLpvPaX3z1AV2vMi0y9yzzdw5Plhbz40AeqznRGkPiqwRdLGga4Rjr6edNWix3zF2h92MpRxByo+Dsip2YUX+0H4RxkDF0uYpX3nuR/V+5GH/zfDLdbTSJf5BHniq+72qMP0aZIunVb+cQ/NFNYyVIIPeA7UPA/ndL6rhDzbb0B/3G8ZTunEebSKRqL+rMuI1/KBmP+5XbOU1kCh3Pj9AUIfutxHXNfxVYq1ceRsHbmOfImjMLZNyzIQNCRI1UhI6cHtZcLuFIW2hDXYSsc0pS/XVbe+aYmqbovUUG3nnnrexMdSwXXea/EDx+GJRDwHyrJISnsDRLYSEm8MV9AbmwMz+nJGQQa2GlALXDcPO3Ip2KDE46zeS9ojloIaIxETpyAhIfp64oxn8uJ/Hk9kIXpslLRexYRBqCVWMlawtvV6yuPKrW8S7OOxqHisP6h0rvFdd6q7v63/Fu5d/C1ZAUEBgb4vSdwWQDaILFBM4W5+KtGdXS12Z9kO678pkiSCiVUXd36BKJ/nWr/Q83IICyNdFkGVbEi3Lroj2vd+VOuJfh8vUVgbiiaVMu1ia6/7+q7Z8GXoXFSkeXM1dmO9gjtqD1uZLGXz2Z+7jq/8avO5swhp86ZrupQMmO8ZhXCKV/tFe2ucYJH8RYSIxrQk8Ehi043K4wVeq63qCLY7tC8lQ/hl656qtlbq+LL11dbI+k7rOe0frOu0KS4aELLwv9LbUBH79n8G5n4pEwEpyqnkrk+FdIkIPJaZkiwhYgxgYJH5jyXArCsdlHArB+hRAR9KXfPjgCVwcxeAvRbdOWA==")
driver=r'''
#include <ctime>
#include <unordered_map>
using Geo=array<unsigned,3>;using Two=array<W,2>;using U=unsigned short;
A pp[120]; time_t started;
Geo geom(Search&s){
 Geo h{};
 for(int m=0;m<32;m++)if(pc(m)==3){
  int ds=0,ends=0,mask=m<<s.k;
  for(int z=mask;z;z&=z-1){int x=lb(z),d=pc(s.g[x]&mask);ds+=d;if(d==1)ends|=1<<x;}
  if(ds==6)h[0]|=1u<<m;
  if(ds==4&&pc(ends)==2&&(s.g[lb(ends)]&s.g[lb(ends&(ends-1))]&~mask))h[1]|=1u<<m;
 }
 for(int z=31;z;){int reach=1<<(lb(z)+s.k);
  for(int f=reach;f;){int a=0;for(;f;f&=f-1)a|=s.g[lb(f)];f=a&~reach;reach|=a;}
  unsigned m=reach>>s.k;h[2]|=1u<<m;z&=~m;
 }return h;
}
map<Geo,array<Geo,120>> geoCache;
const array<Geo,120>& forms(Geo h){
 auto [it,ins]=geoCache.try_emplace(h);
 if(ins)for(int p=0;p<120;p++)for(int m=1;m<32;m++){int f=0;for(int i=0;i<5;i++)if(m>>i&1)f|=1<<pp[p][i];
  for(int j=0;j<3;j++)if(h[j]>>f&1)it->second[p][j]|=1u<<m;}
 return it->second;
}
bool conn(Geo a,Geo b){unsigned reach=1;
 for(int t=0;t<5;t++)for(unsigned z=a[2]|b[2];z;z&=z-1){int m=__builtin_ctz(z);if(m&reach)reach|=m;}return reach==31;}
bool forbid(Geo a,Geo b){return (a[0]&b[1])||(a[1]&b[0]);}
struct Item{Geo h;vector<U> bad;Part q;};vector<Item> items;unordered_multimap<W,int> dedup;
int stamp,seen[N],cnt,empty_,univ,restricted;map<Geo,int> hist;
void process(const Part&q,bool connected){
 if(q.k!=12)return;Search s(q);++stamp;cnt++;
 Bits bad;bad.fill(~W(0));bad.back()=(W(1)<<(N%64))-1;int act[L],na=L;iota(act,act+L,0);bool found=false;
 auto accept=[&](int b){found=true;if(seen[b]==stamp)return false;seen[b]=stamp;auto &src=compat[b];
  for(int i=0;i<na;){int w=act[i];if((bad[w]&=~src[w]))i++;else act[i]=act[--na];}return !na;};
 s.dfs(0,0,accept);if(!found){empty_++;return;}Geo h=geom(s);hist[h]++;
 if(!na)univ++;else{
  restricted++;vector<U> bs;W hash=0;for(int w=0;w<L;w++)if(bad[w]){hash=(hash^bad[w])*0x9e3779b97f4a7c15ULL+w;
   for(W z=bad[w];z;z&=z-1)bs.push_back(64*w+__builtin_ctzll(z));}
  auto range=dedup.equal_range(hash);bool fresh=true;for(auto p=range.first;p!=range.second;++p){auto&e=items[p->second];if(e.h==h&&e.bad==bs){fresh=false;break;}}
  if(fresh){dedup.emplace(hash,items.size());items.push_back({h,move(bs),q});}
 }
 if(cnt%100000==0){printf("B %d restricted %d unique %zu elapsed %ld\n",cnt,restricted,items.size(),long(time(0)-started));fflush(stdout);}
}
void finish(){
 sort(items.begin(),items.end(),[](auto&a,auto&b){return a.bad.size()>b.bad.size();});
 V mx;vector<vector<Two>> al;int freq[N]{};map<Geo,V> cand;map<pair<Geo,Geo>,Two> masks;
 for(int ix=0;ix<(int)items.size();ix++){
  auto&e=items[ix];auto&bad=e.bad;sort(bad.begin(),bad.end(),[&](U a,U b){return freq[a]<freq[b];});
  auto &fs=forms(e.h);auto &same=cand[*min_element(fs.begin(),fs.end())];bool covered=false;
  for(int j:same){
   Geo hm=items[mx[j]].h;auto [it,fresh]=masks.try_emplace(make_pair(hm,e.h));
   if(fresh){auto &hs=forms(hm);for(int p=0;p<120;p++)if(hs[p]==e.h)it->second[p/64]|=W(1)<<(p%64);}
   auto [lo,hi]=it->second;for(int b:bad){lo&=al[j][b][0];hi&=al[j][b][1];if(!(lo|hi))break;}
   if(lo|hi){covered=true;break;}
  }
  if(covered)continue;same.push_back(mx.size());mx.push_back(ix);al.emplace_back(N);auto&m=al.back();
  for(int b:bad)for(int p=0;p<120;p++){int v=permuted[b][p];m[v][p/64]|=W(1)<<(p%64);}
  for(int b=0;b<N;b++)freq[b]+=__builtin_popcountll(m[b][0])+__builtin_popcountll(m[b][1]);
 }
 printf("B %d empty %d universal %d restricted %d unique %zu maxima %zu time %ld\n",cnt,empty_,univ,restricted,items.size(),mx.size(),long(time(0)-started));fflush(stdout);
 int stride=2*mx.size();vector<W> row(N*stride),buf(stride);V act(stride);for(int j=0;j<(int)mx.size();j++){for(int b=0;b<N;b++)for(int i=0;i<2;i++)row[b*stride+2*j+i]=al[j][b][i];vector<Two>().swap(al[j]);}
 long long eligible=0,badOrders=0;
 for(int ix:mx){
  auto&e=items[ix];Search s(e.q);int na=0;++stamp;
  for(int j=0;j<(int)mx.size();j++){auto&hs=forms(items[mx[j]].h);Two v{};for(int p=0;p<120;p++)if(conn(e.h,hs[p])&&!forbid(e.h,hs[p]))v[p/64]|=W(1)<<(p%64);
   for(int i=0;i<2;i++)if(v[i]){int k=2*j+i;act[na++]=k;buf[k]=v[i];eligible+=__builtin_popcountll(v[i]);}}
  auto f=[&](int b){if(seen[b]==stamp)return false;seen[b]=stamp;auto*r=&row[b*stride];
   for(int i=0;i<na;){int k=act[i];if((buf[k]&=r[k]))i++;else act[i]=act[--na];}return !na;};
  if(na)s.dfs(0,0,f);
  for(int h=0;h<na;h++){int k=act[h];for(W w=buf[k];w;w&=w-1){
   int p=64*(k%2)+__builtin_ctzll(w);badOrders++;auto&r=items[mx[k/2]];
   if(badOrders<=200){printf("Q");for(auto [x,y]:e.q.g)printf(" %d %d",x,y);for(auto [x,y]:r.q.g)printf(" %d %d",x+17,y+17);for(int i=0;i<5;i++)printf(" %d %d",12+i,29+pp[p][i]);puts("");fflush(stdout);int sat;assert(scanf("%d",&sat)==1);if(sat)exit(6);}
  }}
 }
 long long all=0,connected=0,blocked=0;
 for(auto &[h,n]:hist)for(auto &[g,m]:hist)for(auto k:forms(g)){long long w=(long long)n*m;all+=w;if(conn(h,k)){connected+=w;if(forbid(h,k))blocked+=w;}}
 printf("17x17 ordered %lld connected %lld connected-motif %lld eligible maximal orders %lld unexplained %lld elapsed %ld\n",all,connected,blocked,eligible,badOrders,long(time(0)-started));
}
int main(){started=time(0);A p{0,1,2,3,4};int i=0;do{pp[i++]=p;}while(next_permutation(p.begin(),p.end()));init();generate(12);finish();}
'''
def check(ed):
    n=34;adj=[[] for _ in range(n)]
    def v(x,y):return 1+min(x,y)+max(x,y)*(max(x,y)-1)//2
    cs=[[-v(x,y)] for x,y in ed]
    for x,y in ed:adj[x].append(y);adj[y].append(x)
    for x,y,z in itertools.combinations(range(n),3):
        a,b,c=v(x,y),v(x,z),v(y,z)
        cs.extend(([-a,-b,c],[-a,b,-c],[a,-b,-c]))
    for ns in adj:
        assert len(ns)==3
        vs=[v(x,y) for x,y in itertools.combinations(ns,2)]
        cs.append(vs);cs.extend([-a,-b] for a,b in itertools.combinations(vs,2))
    with Solver(name='g4',bootstrap_with=cs) as s:
        if not s.solve():return 0
        m=set(s.get_model());c=[min([i]+[j for j in range(i) if v(i,j) in m]) for i in range(n)]
        assert all(c[x]!=c[y] for x,y in ed) and all(len({c[x] for x in ns})==2 for ns in adj)
        print("WITNESS",ed,c,flush=True);return 1
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"s.cpp").write_text(gen+search+driver)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    job=subprocess.Popen(["./s"],cwd=p,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    nq=0
    for line in job.stdout:
        if line.startswith("Q "):
            a=list(map(int,line.split()[1:]));ed=list(zip(a[::2],a[1::2]));nq+=1
            if nq<=2:print("residual",ed,flush=True)
            job.stdin.write(str(check(ed))+"\n");job.stdin.flush()
        else:print(line.rstrip(),flush=True)
    print("exit",job.wait(),"unrestricted queries",nq)
```
