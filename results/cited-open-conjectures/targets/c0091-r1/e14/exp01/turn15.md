```python
from pathlib import Path
import tempfile, subprocess, base64, zlib, itertools
from pysat.solvers import Solver
def unpack(s): return zlib.decompress(base64.b64decode(s)).decode()
gen=unpack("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")
search=unpack("eNqVVUtv2zgQvvtXsIcYZMQklu2khWm66B56KoIFNkAPAhPoQVu0rUclWZaVen/7zlDyY4tdLPZCieTwm/lmPg4HYZaWlW7ygpi0Ii9yPP30aTLmz9IdTT4+8W+SPjtPE/bwNBW70qQr8l3uwPJp+lb1C7+ZqpR+UfiH+Xf+bdGvfumXwJY/LsQA0UMTeS+KFzr3nhVPC7FLS7NKdUTKOCsqkusi2VU6gl3PHY9UfyqLNMWfhuN4YO+FrnZFSia3jXO4o4dFw8TRmmZ5bi2js010M3EoDAsZPUxOZnlordqz1dtbsDPbyqRveZaH2S6taAvGaLQN/tU2rFprNvhCIn2OMmbvX0grlllhp0ZOhVnIkTB3d6z1jJLxjTvm8YN0x6KHbAEDswhUk9yvgL4Y1JmJoCSmoux9QJZmu31LKSSQv/A7lwlY6h3EgB3PX0TsOMws0cSL1Xxko5B9XDETaBrItHAcgfkPIA4AIZciTRckfx9xl4/55Cii7B1P1AB+chTNWlZD1Le1Y0FzD1KqeO5h1iOmmEDftZKBOO5js9U01U311hXVr0yW0vw+0CuTUsbze51GlDFMH/HLUhcVTQspn6+pBeA9mD+LAKhd0+kIAMgpXj49WoKmgRPA6h+iN7Mcoq9v3bGDVRBnrQXKM43jKNlF/79iB1cPD6QlOsW4SgKeShNpjgwCE0U6JQCjC5MV7J58zQpSxRpVmpWm0iTIGhLGWVbqDggl0CEQP8ngEiUH4m+32R5uyAmnJH4aWcuLjzDbZruCRKYEWYZVB7YssgQ8VPEJsrMq72EbE+J7j8qbqiuhgkbnj8JgsnFhLUe8kZishwlfSqwyTizrc4kOcOown4pDp77DB9kMhzAu2clCg4UGC91ZaGsB44H5gOatbeqxqgeumeilsJZyaqVBLvXzvZE6o65h6l6mG5iOL9MtTCeXaQLTqcJ71FGvba0ppQblsGY4buy4tWOiRH8TQRw1tD71U36nLpvPaX3z1AV2vMi0y9yzzdw5Plhbz40AeqznRGkPiqwRdLGga4Rjr6edNWix3zF2h92MpRxByo+Dsip2YUX+0H4RxkDF0uYpX3nuR/V+5GH/zfDLdbTSJf5BHniq+72qMP0aZIunVb+cQ/NFNYyVIIPeA7UPA/ndL6rhDzbb0B/3G8ZTunEebSKRqL+rMuI1/KBmP+5XbOU1kCh3Pj9AUIfutxHXNfxVYq1ceRsHbmOfImjMLZNyzIQNCRI1UhI6cHtZcLuFIW2hDXYSsc0pS/XVbe+aYmqbovUUG3nnnrexMdSwXXea/EDx+GJRDwHyrJISnsDRLYSEm8MV9AbmwMz+nJGQQa2GlALXDcPO3Ip2KDE46zeS9ojloIaIxETpyAhIfp64oxn8uJ/Hk9kIXpslLRexYRBqCVWMlawtvV6yuPKrW8S7OOxqHisP6h0rvFdd6q7v63/Fu5d/C1ZAUEBgb4vSdwWQDaILFBM4W5+KtGdXS12Z9kO678pkiSCiVUXd36BKJ/nWr/Q83IICyNdFkGVbEi3Lroj2vd+VOuJfh8vUVgbiiaVMu1ia6/7+q7Z8GXoXFSkeXM1dmO9gjtqD1uZLGXz2Z+7jq/8avO5swhp86ZrupQMmO8ZhXCKV/tFe2ucYJH8RYSIxrQk8Ehi043K4wVeq63qCLY7tC8lQ/hl656qtlbq+LL11dbI+k7rOe0frOu0KS4aELLwv9LbUBH79n8G5n4pEwEpyqnkrk+FdIkIPJaZkiwhYgxgYJH5jyXArCsdlHArB+hRAR9KXfPjgCVwcxeAvRbdOWA==")
driver=r'''
#include <ctime>
#include <set>
using Geo=array<unsigned,3>;using Two=array<W,2>;A pp[120];unsigned triples,ta[N];time_t start;
void prep(){
 A p{0,1,2,3,4};int ix=0;do{pp[ix++]=p;}while(next_permutation(p.begin(),p.end()));
 for(int m=1;m<32;m++)if(pc(m)==3){triples|=1u<<m;for(int b=0;b<N;b++){auto z=decode(rep[b]);int i[3],j=0;for(int w=m;w;w&=w-1)i[j++]=lb(w);
  array<int,4> t{0,1,2,3};do{bool ok=true;for(int j=0;j<3;j++){int d=z[i[j]],x=d/3;ok&=x!=t[j]&&opp(d)!=t[j]&&x!=t[3];}
   if(ok){ta[b]|=1u<<m;break;}}while(next_permutation(t.begin(),t.end()));}}
}
struct Local{
 V g,order;int c[20]{},n,ne[20]{},nt[20]{},a[20][3],t[20][3][2];
 Local(V gr):g(gr),n(g.size()){
  int done=0;for(int j=0;j<n;j++){int best=-1,u=0;for(int v=0;v<n;v++)if(!(done>>v&1)){
   int s=100*pc(done&g[v]);for(int w=g[v];w;w&=w-1)if(pc(g[lb(w)])==3){int d=pc(g[lb(w)]&done);s+=d==2?310:d==1?23:0;}
   if(j<3)s=(v==j?10000:0);if(s>best)best=s,u=v;}
   order.push_back(u);for(int z=g[u]&done;z;z&=z-1)a[j][ne[j]++]=lb(z);
   for(int z=g[u];z;z&=z-1){int h=g[lb(z)]&done;if(pc(g[lb(z)])==3&&pc(h)==2){int i=nt[j]++;t[j][i][0]=lb(h);t[j][i][1]=lb(h&(h-1));}}
   done|=1<<u;}
 }
 bool dfs(int j,int used){if(j==n)return true;int m=(1<<(used+1))-1;
  for(int i=0;i<ne[j];i++)m&=~c[a[j][i]];
  for(int i=0;i<nt[j];i++){int x=c[t[j][i][0]],y=c[t[j][i][1]];m&=x==y?~x:x|y;}
  for(;m;m&=m-1){int x=m&-m;c[order[j]]=x;if(dfs(j+1,max(used,lb(x)+1)))return true;}return false;}
};
map<V,bool> cache;
bool triangleUnsat(Search&s,int m){
 int verts=m<<s.k,keep=verts;for(int z=verts;z;z&=z-1)keep|=s.g[lb(z)];
 V list;for(int z=verts;z;z&=z-1)list.push_back(lb(z));for(int z=keep&~verts;z;z&=z-1)list.push_back(lb(z));
 V g(3+list.size());g[0]=6|8;g[1]=5|16;g[2]=3|32;
 for(int i=0;i<(int)list.size();i++){if(i<3)g[i+3]|=1<<i;for(int j=0;j<(int)list.size();j++)if(s.g[list[i]]>>list[j]&1)g[i+3]|=1<<(j+3);}
 auto [it,new_]=cache.emplace(g,false);if(new_){Local l(g);it->second=!l.dfs(0,0);}return it->second;
}
Geo geom(Search&s,unsigned possibleBad){Geo g{};
 for(unsigned z=possibleBad;z;z&=z-1){int m=__builtin_ctz(z);if(triangleUnsat(s,m))g[1]|=1u<<m;}
 for(int z=31;z;){int reach=1<<(lb(z)+s.k);
  for(int f=reach;f;){int a=0;for(;f;f&=f-1)a|=s.g[lb(f)];f=a&~reach;reach|=a;}
  unsigned m=reach>>s.k;g[2]|=1u<<m;if(pc(reach)==3&&pc(m)==3)g[0]|=1u<<m;z&=~m;
 }return g;
}
map<Geo,array<Geo,120>> geomCache;
const array<Geo,120>& forms(Geo h){
 auto [it,new_]=geomCache.try_emplace(h);
 if(new_)for(int p=0;p<120;p++)for(int m=1;m<32;m++){int f=0;for(int i=0;i<5;i++)if(m>>i&1)f|=1<<pp[p][i];
  for(int j=0;j<3;j++)if(h[j]>>f&1)it->second[p][j]|=1u<<m;}
 return it->second;
}
bool conn(Geo a,Geo b){unsigned reach=1;
 for(int t=0;t<5;t++)for(unsigned z=a[2]|b[2];z;z&=z-1){int m=__builtin_ctz(z);if(m&reach)reach|=m;}return reach==31;}
bool forbid(Geo a,Geo b){return (a[0]&b[1])||(a[1]&b[0]);}
bool isS(Search&s){if(s.k!=4)return false;set<int> pairs;for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(s.g[i]>>j&1)pairs.insert((1<<i)|(1<<j));
 for(int i=4;i<9;i++){if(s.g[i]>>4)return false;pairs.insert(s.g[i]);}return pairs.size()==6;}
struct Item{Part q;Geo h;vector<unsigned short> bad;};vector<Item> items;
int count_[13][2]{},empty_[13][2]{},seen[N],stamp;
map<tuple<int,Geo>,int> hist;int stride;V mx,act;vector<W> row,buf;map<Geo,vector<W>> maskCache;long long badB,badOrders;
void kernel(){
 sort(items.begin(),items.end(),[](auto&a,auto&b){return a.bad.size()>b.bad.size();});
 vector<vector<Two>> al;int freq[N]{};map<Geo,V> cand;map<pair<Geo,Geo>,Two> masks;
 for(int ix=0;ix<(int)items.size();ix++){
  auto&e=items[ix];auto&bad=e.bad;sort(bad.begin(),bad.end(),[&](int a,int b){return freq[a]<freq[b];});
  auto &fs=forms(e.h);Geo key=*min_element(fs.begin(),fs.end());auto &same=cand[key];bool covered=false;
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
 stride=2*mx.size();printf("restricted %zu maximal %zu time %ld\n",items.size(),mx.size(),long(time(0)-start));fflush(stdout);
 row.resize(N*stride);buf.resize(stride);act.resize(stride);
 for(int j=0;j<(int)mx.size();j++){for(int b=0;b<N;b++)for(int t=0;t<2;t++)row[b*stride+2*j+t]=al[j][b][t];vector<Two>().swap(al[j]);}
}
void process(const Part&q,bool connected){
 Search s(q);if(isS(s))return;int k=q.k;count_[k][connected]++;++stamp;unsigned possible=triples;
 if(k<12){
  Bits bad;bad.fill(~W(0));bad.back()=(W(1)<<(N%64))-1;int act_[L],na=L;iota(act_,act_+L,0);bool found=false;
  auto accept=[&](int b){found=true;if(seen[b]==stamp)return false;seen[b]=stamp;possible&=~ta[b];
   for(int i=0;i<na;){int w=act_[i];if((bad[w]&=~compat[b][w]))i++;else act_[i]=act_[--na];}return !na;};
  s.dfs(0,0,accept);if(!found){empty_[k][connected]++;return;}Geo h=geom(s,possible);hist[{k,h}]++;
  if(!na)return;vector<unsigned short> v;for(int w=0;w<L;w++)for(W z=bad[w];z;z&=z-1)v.push_back(w*64+__builtin_ctzll(z));items.push_back({q,h,move(v)});return;
 }
 if(!stride)kernel();int na=-1;
 auto accept=[&](int b){if(seen[b]==stamp)return false;seen[b]=stamp;possible&=~ta[b];W*a=&row[b*stride];
  if(na<0){na=0;for(int j=0;j<stride;j++)if((buf[j]=a[j]))act[na++]=j;}
  else for(int i=0;i<na;){int j=act[i];if((buf[j]&=a[j]))i++;else act[i]=act[--na];}return !na;};
 s.dfs(0,0,accept);if(na<0){empty_[k][connected]++;return;}Geo h=geom(s,possible);hist[{k,h}]++;if(!na)return;
 auto [it,fresh]=maskCache.try_emplace(h);if(fresh){auto &m=it->second;m.resize(stride);for(int j=0;j<(int)mx.size();j++){auto&hs=forms(items[mx[j]].h);
  for(int p=0;p<120;p++)if(conn(h,hs[p])&&!forbid(h,hs[p]))m[2*j+p/64]|=W(1)<<(p%64);}}
 bool bad=false;for(int i=0;i<na;i++){int j=act[i];for(W w=buf[j]&it->second[j];w;w&=w-1){
  int p=64*(j%2)+__builtin_ctzll(w);auto &cap=items[mx[j/2]].q;bad=true;badOrders++;
  if(badOrders<=3 || (badOrders%10000==0&&badOrders<=110000)){
   G g=q.g;for(auto [x,y]:cap.g)g.emplace_back(x+17,y+17);for(int i=0;i<5;i++)g.emplace_back(12+i,17+cap.k+pp[p][i]);
   printf("Q %d",22+cap.k);for(auto [x,y]:g)printf(" %d %d",x,y);puts("");fflush(stdout);int sat;assert(scanf("%d",&sat)==1);if(sat)exit(6);
  }
 }}badB+=bad;
}
int main(){start=time(0);init();prep();generate(12);
 long long total=0,ct=0,ob=0,cob=0;
 for(auto &[key,n]:hist){auto[k,h]=key;if(k!=12)continue;for(auto &[key2,m]:hist){auto[z,t]=key2;if(z==12)continue;
  for(auto a:forms(t)){long long w=(long long)n*m;bool c=conn(h,a),f=forbid(h,a);total+=w;ct+=w*c;ob+=w*f;cob+=w*(c&&f);}
 }}
 printf("17-by-smaller total %lld connected %lld certified impossible %lld connected impossible %lld residual B %lld residual kernel orders %lld relaxed shapes %zu elapsed %ld\n",total,ct,ob,cob,badB,badOrders,cache.size(),long(time(0)-start));}
'''
def audit(n,ed,detail):
    adj=[[] for _ in range(n)]
    def v(x,y):return 1+min(x,y)+max(x,y)*(max(x,y)-1)//2
    cs=[[-v(x,y)] for x,y in ed]
    for x,y in ed:adj[x].append(y);adj[y].append(x)
    for x,y,z in itertools.combinations(range(n),3):
        a,b,c=v(x,y),v(x,z),v(y,z)
        cs.extend(([-a,-b,c],[-a,b,-c],[a,-b,-c]))
    top=n*(n-1)//2+1
    for i,ns in enumerate(adj):
        vs=[v(x,y) for x,y in itertools.combinations(ns,2)]
        cs.append([-(top+i),*vs]);cs.extend([-(top+i),-a,-b] for a,b in itertools.combinations(vs,2))
    with Solver(name='g4',bootstrap_with=cs) as s:
        if s.solve(assumptions=list(range(top,top+n))):
            m=set(s.get_model());c=[min([i]+[j for j in range(i) if v(i,j) in m]) for i in range(n)]
            assert all(c[x]!=c[y] for x,y in ed) and all(len({c[x] for x in ns})==2 for ns in adj)
            print("WITNESS",ed,c,flush=True);return 1
        if detail:
            core=list(s.get_core())
            for a in list(core):
                sub=[x for x in core if x!=a]
                if not s.solve(assumptions=sub):core=sub
            print("residual",n,ed,"required neighbourhoods",[x-top for x in core],flush=True)
    return 0
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"s.cpp").write_text(gen+search+driver)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    job=subprocess.Popen(["./s"],cwd=p,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    nq=0
    for line in job.stdout:
        if line.startswith("Q "):
            a=list(map(int,line.split()[1:]));ed=list(zip(a[1::2],a[2::2]));nq+=1
            job.stdin.write(str(audit(a[0],ed,nq in (1,4,8)))+"\n");job.stdin.flush()
        else: print(line.rstrip(),flush=True)
    print("exit",job.wait(),"audited residuals",nq)
    print("DRIVER",base64.b64encode(zlib.compress(driver.encode(),9)).decode())
```
