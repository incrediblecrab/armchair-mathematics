```python
from pathlib import Path
import tempfile, subprocess, base64, zlib
def unpack(s): return zlib.decompress(base64.b64decode(s)).decode()
gen=unpack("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")
search=unpack("eNqVVUtv2zgQvvtXsIcYZMQklu2khWm66B56KoIFNkAPAhPoQVu0rUclWZaVen/7zlDyY4tdLPZCieTwm/lmPg4HYZaWlW7ygpi0Ii9yPP30aTLmz9IdTT4+8W+SPjtPE/bwNBW70qQr8l3uwPJp+lb1C7+ZqpR+UfiH+Xf+bdGvfumXwJY/LsQA0UMTeS+KFzr3nhVPC7FLS7NKdUTKOCsqkusi2VU6gl3PHY9UfyqLNMWfhuN4YO+FrnZFSia3jXO4o4dFw8TRmmZ5bi2js010M3EoDAsZPUxOZnlordqz1dtbsDPbyqRveZaH2S6taAvGaLQN/tU2rFprNvhCIn2OMmbvX0grlllhp0ZOhVnIkTB3d6z1jJLxjTvm8YN0x6KHbAEDswhUk9yvgL4Y1JmJoCSmoux9QJZmu31LKSSQv/A7lwlY6h3EgB3PX0TsOMws0cSL1Xxko5B9XDETaBrItHAcgfkPIA4AIZciTRckfx9xl4/55Cii7B1P1AB+chTNWlZD1Le1Y0FzD1KqeO5h1iOmmEDftZKBOO5js9U01U311hXVr0yW0vw+0CuTUsbze51GlDFMH/HLUhcVTQspn6+pBeA9mD+LAKhd0+kIAMgpXj49WoKmgRPA6h+iN7Mcoq9v3bGDVRBnrQXKM43jKNlF/79iB1cPD6QlOsW4SgKeShNpjgwCE0U6JQCjC5MV7J58zQpSxRpVmpWm0iTIGhLGWVbqDggl0CEQP8ngEiUH4m+32R5uyAmnJH4aWcuLjzDbZruCRKYEWYZVB7YssgQ8VPEJsrMq72EbE+J7j8qbqiuhgkbnj8JgsnFhLUe8kZishwlfSqwyTizrc4kOcOown4pDp77DB9kMhzAu2clCg4UGC91ZaGsB44H5gOatbeqxqgeumeilsJZyaqVBLvXzvZE6o65h6l6mG5iOL9MtTCeXaQLTqcJ71FGvba0ppQblsGY4buy4tWOiRH8TQRw1tD71U36nLpvPaX3z1AV2vMi0y9yzzdw5Plhbz40AeqznRGkPiqwRdLGga4Rjr6edNWix3zF2h92MpRxByo+Dsip2YUX+0H4RxkDF0uYpX3nuR/V+5GH/zfDLdbTSJf5BHniq+72qMP0aZIunVb+cQ/NFNYyVIIPeA7UPA/ndL6rhDzbb0B/3G8ZTunEebSKRqL+rMuI1/KBmP+5XbOU1kCh3Pj9AUIfutxHXNfxVYq1ceRsHbmOfImjMLZNyzIQNCRI1UhI6cHtZcLuFIW2hDXYSsc0pS/XVbe+aYmqbovUUG3nnnrexMdSwXXea/EDx+GJRDwHyrJISnsDRLYSEm8MV9AbmwMz+nJGQQa2GlALXDcPO3Ip2KDE46zeS9ojloIaIxETpyAhIfp64oxn8uJ/Hk9kIXpslLRexYRBqCVWMlawtvV6yuPKrW8S7OOxqHisP6h0rvFdd6q7v63/Fu5d/C1ZAUEBgb4vSdwWQDaILFBM4W5+KtGdXS12Z9kO678pkiSCiVUXd36BKJ/nWr/Q83IICyNdFkGVbEi3Lroj2vd+VOuJfh8vUVgbiiaVMu1ia6/7+q7Z8GXoXFSkeXM1dmO9gjtqD1uZLGXz2Z+7jq/8avO5swhp86ZrupQMmO8ZhXCKV/tFe2ucYJH8RYSIxrQk8Ehi043K4wVeq63qCLY7tC8lQ/hl656qtlbq+LL11dbI+k7rOe0frOu0KS4aELLwv9LbUBH79n8G5n4pEwEpyqnkrk+FdIkIPJaZkiwhYgxgYJH5jyXArCsdlHArB+hRAR9KXfPjgCVwcxeAvRbdOWA==")
driver=r'''
#include <ctime>
#include <cstdlib>
#include <set>
int root=-1;time_t startTime;
struct UF{int c[34];W no[34]{};};
int nn,tv[34][3],tn;G edges_;
bool solve(UF &s,W rem){
 if(!rem)return true;
 int bv=-1,bm=0,bc=4;
 for(W z=rem;z;z&=z-1){int v=__builtin_ctzll(z);int h[3];for(int i=0;i<3;i++)h[i]=s.c[tv[v][i]];
  int m=0;for(int i=0;i<3;i++){int a=h[i],b=h[(i+1)%3],c=h[(i+2)%3];
   if(!(s.no[a]>>b&1)&&a!=c&&b!=c)m|=1<<i;}
  int k=pc(m);if(!k)return false;if(k<bc){bv=v;bm=m;bc=k;}}
 for(int i=0;i<3;i++)if(bm>>i&1){
  int a=s.c[tv[bv][i]],b=s.c[tv[bv][(i+1)%3]],c=s.c[tv[bv][(i+2)%3]];UF t=s;
  if(a!=b){for(int j=0;j<nn;j++){if(t.c[j]==b)t.c[j]=a;if(t.no[j]>>b&1)t.no[j]|=W(1)<<a;}t.no[a]|=t.no[b];}
  t.no[c]|=W(1)<<a;t.no[a]|=W(1)<<c;
  if(solve(t,rem^(W(1)<<bv))){s=t;return true;}
 }
 return false;
}
bool unrestricted(const Part&q,const Part*r=nullptr,A p={}){
 nn=q.k+5;edges_=q.g;if(r){for(auto [x,y]:r->g)edges_.emplace_back(nn+x,nn+y);
  for(int i=0;i<5;i++)edges_.emplace_back(q.k+p[i],nn+r->k+i);nn+=r->k+5;}
 V adj[34];UF s{};iota(s.c,s.c+nn,0);for(auto [x,y]:edges_){adj[x].push_back(y);adj[y].push_back(x);
  s.no[x]|=W(1)<<y;s.no[y]|=W(1)<<x;}
 tn=0;for(int i=0;i<nn;i++)if(adj[i].size()==3){copy_n(adj[i].begin(),3,tv[tn]);tn++;}
 if(!solve(s,(W(1)<<tn)-1))return false;
 for(auto [x,y]:edges_)assert(s.c[x]!=s.c[y]);for(int i=0;i<tn;i++)assert(set<int>({s.c[tv[i][0]],s.c[tv[i][1]],s.c[tv[i][2]]}).size()==2);
 printf("UNRESTRICTED WITNESS n%d edges",nn);for(auto [x,y]:edges_)printf(" %d-%d",x,y);printf(" colours");for(int i=0;i<nn;i++)printf(" %d",s.c[i]);puts("");fflush(stdout);return true;
}
bool isS(Search &s){if(s.k!=4)return false;set<int> pairs;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(s.g[i]>>j&1)pairs.insert((1<<i)|(1<<j));
 for(int i=4;i<9;i++){if(s.g[i]>>4)return false;pairs.insert(s.g[i]);}return pairs.size()==6;}
struct Item{int sz;Part q;Bits bad;};vector<Item> items;
int vis[N],stamp,caps,smallEmpty,smallUni,skipS;
vector<Part> ker;vector<W> row;int stride;A pp[120];vector<int> active;vector<W> buf;
int big[2]{},bigEmpty[2]{},partial[2]{},badOrders[2]{},badConnected[2]{};
void stats(){printf("17 connected/all %d/%d; empty %d/%d; shores failing a kernel order %d/%d; kernel bad orders %d/%d (connected joins %d/%d); root %d elapsed %ld\n",big[1],big[0]+big[1],bigEmpty[1],bigEmpty[0]+bigEmpty[1],partial[1],partial[0]+partial[1],badOrders[1],badOrders[1]+badOrders[0],badConnected[1],badConnected[1]+badConnected[0],root,(long)(time(0)-startTime));fflush(stdout);}
void kernel(){
 sort(items.begin(),items.end(),[](auto&a,auto&b){return a.sz>b.sz;});
 using Al=vector<array<W,2>>;vector<Al> maxs;int freq[N]{};
 for(auto &e:items){V bad;for(int w=0;w<L;w++)for(W v=e.bad[w];v;v&=v-1)bad.push_back(64*w+__builtin_ctzll(v));
  sort(bad.begin(),bad.end(),[&](int a,int b){return freq[a]<freq[b];});
  bool ok=false;for(auto &m:maxs){W lo=~W(0),hi=(W(1)<<56)-1;for(int b:bad){lo&=m[b][0];hi&=m[b][1];if(!(lo|hi))break;}if(lo|hi){ok=true;break;}}
  if(ok)continue;
  Al m(N);for(int b:bad)for(int p=0;p<120;p++){int v=permuted[b][p];m[v][p/64]|=W(1)<<(p%64);}
  for(int b=0;b<N;b++)freq[b]+=__builtin_popcountll(m[b][0])+__builtin_popcountll(m[b][1]);maxs.push_back(move(m));ker.push_back(e.q);
 }
 stride=2*ker.size();row.resize(N*stride);for(int b=0;b<N;b++)for(int j=0;j<(int)ker.size();j++)for(int s=0;s<2;s++)row[b*stride+2*j+s]=maxs[j][b][s];
 // align[v][p] means v is the p-permutation of a cap-forbidden box;
 // the inverse order is used when building the actual join.
 A id{0,1,2,3,4};int p=0;do{for(int j=0;j<5;j++)pp[p][id[j]]=j;p++;}while(next_permutation(id.begin(),id.end()));
 buf.resize(stride);active.resize(stride);printf("small %d empty %d universal %d S removed %d nonuniversal %zu maxima %zu time %ld\n",caps,smallEmpty,smallUni,skipS,items.size(),ker.size(),(long)(time(0)-startTime));fflush(stdout);
 items.clear();items.shrink_to_fit();
}
bool connectedJoin(const Part&q,const Part&r,A p){
 int n=q.k+5;W a[34]{};auto ed=[&](int x,int y){a[x]|=W(1)<<y;a[y]|=W(1)<<x;};
 for(auto [x,y]:q.g)ed(x,y);for(auto [x,y]:r.g)ed(n+x,n+y);for(int i=0;i<5;i++)ed(q.k+p[i],n+r.k+i);
 W reach=1;for(W f=1;f;){W g=0;for(;f;f&=f-1)g|=a[__builtin_ctzll(f)];f=g&~reach;reach|=g;}return __builtin_popcountll(reach)==n+r.k+5;
}
void process(const Part&q,bool connected){
 Search s(q);stamp++;
 if(q.k<12){
  caps++;if(isS(s)){skipS++;return;}Bits bad;bad.fill(~W(0));bad.back()=(W(1)<<(N%64))-1;
  int act[L],na=L;iota(act,act+L,0);bool found=false;
  auto accept=[&](int b){found=true;if(vis[b]==stamp)return false;vis[b]=stamp;
   for(int i=0;i<na;){int w=act[i];if((bad[w]&=~compat[b][w]))i++;else act[i]=act[--na];}return !na;};
  s.dfs(0,0,accept);if(!found){smallEmpty++;if(unrestricted(q))exit(4);return;}if(!na){smallUni++;return;}
  int sz=0;for(W w:bad)sz+=__builtin_popcountll(w);items.push_back({sz,q,bad});return;
 }
 if(!stride)kernel();big[connected]++;
 int na=-1;
 auto accept=[&](int b){if(vis[b]==stamp)return false;vis[b]=stamp;const W*a=&row[b*stride];
  if(na<0){na=0;for(int j=0;j<stride;j++)if(a[j])buf[j]=a[j],active[na++]=j;}
  else for(int i=0;i<na;){int j=active[i];if((buf[j]&=a[j]))i++;else active[i]=active[--na];}
  return !na;};
 s.dfs(0,0,accept);
 if(na<0){bigEmpty[connected]++;if(unrestricted(q))exit(5);}
 else if(na){partial[connected]++;for(int i=0;i<na;i++){int j=active[i];for(W w=buf[j];w;w&=w-1){
  int z=64*(j%2)+__builtin_ctzll(w);auto &r=ker[j/2];badOrders[connected]++;
  if(!connectedJoin(q,r,pp[z]))continue;badConnected[connected]++;
  if(unrestricted(q,&r,pp[z]))exit(6);
 }}
 if(partial[0]+partial[1]<=10){printf("four-failing B %d core %d",connected,root);for(auto [x,y]:q.g)printf(" %d-%d",x,y);puts("");fflush(stdout);}
 }
 if((big[1]+big[0])%200000==0)stats();
}
int main(){startTime=time(0);init();generate(12);stats();}
'''
gen=gen.replace('for(auto &g:cur)Core c(n,g);','for(auto &g:cur){if(n==12)root++;Core c(n,g);}')
gen='extern int root;\n'+gen
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"s.cpp").write_text(gen+search+driver)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    try: print("return",subprocess.run(["./s"],cwd=p,timeout=277).returncode)
    except subprocess.TimeoutExpired: print("time slice expired")
```
