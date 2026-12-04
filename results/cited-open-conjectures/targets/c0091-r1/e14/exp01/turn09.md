```python
from pathlib import Path
import tempfile, subprocess, base64, zlib, itertools
from pysat.solvers import Solver
gen=zlib.decompress(base64.b64decode("eNqNV1FvozgQfs+voDpdhBc3l3R3T6s4Zh/uoQ8rrfrUF4ROECgxSUyCCW1C+O83M4aEtKu7k1owY3tmPPPN58noN6WXm0OSOotokxWlqlZbfzQQlmV0HAqWkTFpWd2ITJUo/VFUDCXbaDf81IdtWqrlUFSny6oo/dHBKJ05OtqmZhctUwdUiU74LO2iBZoTVvbYy3aRogmOk/3sUz/77IuRqcrDsnL+inShm5ED6xzNo2D2EOJ/04pnJ05NJR6dTIyculCJkxXuk7NjsNp5KUpXCNY8OXuB4+hQFc54NYdZ9eKuJkadUpdJOWPNfrI7mNXfcbRcuysmloWulD6kogU1DkRicdBGZTpN+LMfkzL05TBfsaafcU5yOjCTkxlYVHViHNfznFWejIJDGNShOMkvn05eJdo4OIUDDw7MGu61jat5zIYuVhOTgo8JrIOT7C4n2XcjFpdptBYw8Rrt3L1Vhw7k8n528UaBZwoTcNHAhPI8hioDFXYyfzYeu/liej4PhItdkPdjxnKpBBp4wXWseXbMOxua9PayNSxfg2wNMjM4VRSghWAahjBY04ChXlSMaZ6k2111dNn5bBb4zUhIRzRMlGl1KDWd9BpudJMAIHdijy6nZWRS90XpxKXvOM2Udhm3kyBlvIYw7CdKY9W4+36Fl/Pnpm6ZAIDZgMIfAdO1sIR8mMp5BICxuXY1ay5YCN74MUSoRMFbGBxDzxNworc7eWQRfIIQJOj3s1PDRqGKKnLri2t159eUbD+RE++B9aswY1ZykOWex6ub8E8h/Bi7oAopCRlGdgOla/OgeI4HbC/19xSVFWF5zXOqtVZ0RYozvrODpwlmn8Pgz1BQFe7KYpka49qg4KrxnsdFsXFAomFvCtgd0VIT1amLK5w91eV+kkv5lfUa9hx8SJlINybtDO0nAA5YNiyZbQFa9gz97kmjKFNgAXTXJmg7ZA6uksHHDt+8oOdrMPsW9ucjNiWOmn3z/WhZmZ5nILMUzYQTExg4EHqfSAmpv9kWA0/d5mlLeWqu4JAZAF/E8JDg1w4QgSVwDENP3YOAUCNaND84cnyDedT+JosgCS/GjmDsCAA42pq+c9FL3z+OZ2w8Jiy+hVISBI9QJZSeYi0x3u8cTnpeoF0F+Bne2Y07+xUy2PgSQY46IijWDI8hjxwDlXgzjsbP7myxOGKW2i6MSbochNHYGC62ljo3BQQmCScvqjSVtGNLfN8f5lMsomQ8RinN3c9CBju20ZvbbAo+g0yirCUO6c9zkptCGO+0kF/FCc70irtPHN1AJ2HmNqoQNsM6wZXc4znmwjqJEXpdqU3qQmLH41dMonwNMJkhU7bWLzN+PzGw8eisCKG11P+Gk4jHHU6uBT6FAke1WOOsWd2WcQRMJiJZI7l8mALwtFR5jeaGr1piNCyZjs2gbNg8czPGkcv41s16tm/+F5YxcB3dsR7BiG2iOyCm/6DCvqYGFIfjBNCcoDkUrNTHy0z3QO3BrgDsdrkBwMLt8iF+CQXPeHI2/UQrCrgKQsAMaDH+SjGwYzgWFrjdEooloJgqrUVwT5GZEUA0IN7s2OPKfp986IrWHeMti22stI30D255lfyhJ4GdRnBJpW9UEXc5vdZw81Xr/gp+6EHUU9xBTnktf4DrF6SaOWzosvMig3FoY8Uau9VRC3Pvr78fPDWvgWvwQ7RXoBPo5iDN3t8RQAWMw7UMtXzwJO2r6Z2Ltqfu5gf/yrOWEy8My+qSs0TSaYVKFg/f4NmnNpIPn1yV/PGF8RhQ8/sXb4Y4iXyIQOzn57MLd0QMJHYn19AOuJGU6/E490GU38eLz4xdOriRY0u2lvbyiMIgDgeoAR+sE98p3PO+JapvWqIG436l3nENQME20SbyB1/fRxwsw63CFRO0uNjZtUh2rU18lmroPyqb+Z/XSsrlZwAiMBKVMabzFtU5+fDhlnaVN2O/w11tC3nKc4g2FXKHv0ffWR7K5rGBuVnLB8+Wk3B6Ec5Q2IprbrR8EHohfwrtyYdBMzPO5qCTIVU4S1fz7BoGzTUknKoAkqWl/Nn1oSNqoZ85+KPfKvFeF6V8K3uG+TUJIosi2Ssie4Vk/z7Hv6RIWAmx3drQYofqQ9RQUU6K8htFSMW3bdKWGiSsvTupqBGW6nzOEXdsNUBEBg0rs6SRL4Az+v5x1TVvTRNxDXGO6QmR8jDq8KRR2/U3uFvKf99uN9686YojBf9hF09tb9NuPwnslfpeI/W2mGLvgcNPIkhcjz/bbC0n1IPz7iNjFuiIuMlyk0Zll0mb6VRX5XEOShjOv+vbaLL/SUPNwT+Z1+oo")).decode()
search=zlib.decompress(base64.b64decode("eNqVVUtv2zgQvvtXsIcYZMQklu2khWm66B56KoIFNkAPAhPoQVu0rUclWZaVen/7zlDyY4tdLPZCieTwm/lmPg4HYZaWlW7ygpi0Ii9yPP30aTLmz9IdTT4+8W+SPjtPE/bwNBW70qQr8l3uwPJp+lb1C7+ZqpR+UfiH+Xf+bdGvfumXwJY/LsQA0UMTeS+KFzr3nhVPC7FLS7NKdUTKOCsqkusi2VU6gl3PHY9UfyqLNMWfhuN4YO+FrnZFSia3jXO4o4dFw8TRmmZ5bi2js010M3EoDAsZPUxOZnlordqz1dtbsDPbyqRveZaH2S6taAvGaLQN/tU2rFprNvhCIn2OMmbvX0grlllhp0ZOhVnIkTB3d6z1jJLxjTvm8YN0x6KHbAEDswhUk9yvgL4Y1JmJoCSmoux9QJZmu31LKSSQv/A7lwlY6h3EgB3PX0TsOMws0cSL1Xxko5B9XDETaBrItHAcgfkPIA4AIZciTRckfx9xl4/55Cii7B1P1AB+chTNWlZD1Le1Y0FzD1KqeO5h1iOmmEDftZKBOO5js9U01U311hXVr0yW0vw+0CuTUsbze51GlDFMH/HLUhcVTQspn6+pBeA9mD+LAKhd0+kIAMgpXj49WoKmgRPA6h+iN7Mcoq9v3bGDVRBnrQXKM43jKNlF/79iB1cPD6QlOsW4SgKeShNpjgwCE0U6JQCjC5MV7J58zQpSxRpVmpWm0iTIGhLGWVbqDggl0CEQP8ngEiUH4m+32R5uyAmnJH4aWcuLjzDbZruCRKYEWYZVB7YssgQ8VPEJsrMq72EbE+J7j8qbqiuhgkbnj8JgsnFhLUe8kZishwlfSqwyTizrc4kOcOown4pDp77DB9kMhzAu2clCg4UGC91ZaGsB44H5gOatbeqxqgeumeilsJZyaqVBLvXzvZE6o65h6l6mG5iOL9MtTCeXaQLTqcJ71FGvba0ppQblsGY4buy4tWOiRH8TQRw1tD71U36nLpvPaX3z1AV2vMi0y9yzzdw5Plhbz40AeqznRGkPiqwRdLGga4Rjr6edNWix3zF2h92MpRxByo+Dsip2YUX+0H4RxkDF0uYpX3nuR/V+5GH/zfDLdbTSJf5BHniq+72qMP0aZIunVb+cQ/NFNYyVIIPeA7UPA/ndL6rhDzbb0B/3G8ZTunEebSKRqL+rMuI1/KBmP+5XbOU1kCh3Pj9AUIfutxHXNfxVYq1ceRsHbmOfImjMLZNyzIQNCRI1UhI6cHtZcLuFIW2hDXYSsc0pS/XVbe+aYmqbovUUG3nnnrexMdSwXXea/EDx+GJRDwHyrJISnsDRLYSEm8MV9AbmwMz+nJGQQa2GlALXDcPO3Ip2KDE46zeS9ojloIaIxETpyAhIfp64oxn8uJ/Hk9kIXpslLRexYRBqCVWMlawtvV6yuPKrW8S7OOxqHisP6h0rvFdd6q7v63/Fu5d/C1ZAUEBgb4vSdwWQDaILFBM4W5+KtGdXS12Z9kO678pkiSCiVUXd36BKJ/nWr/Q83IICyNdFkGVbEi3Lroj2vd+VOuJfh8vUVgbiiaVMu1ia6/7+q7Z8GXoXFSkeXM1dmO9gjtqD1uZLGXz2Z+7jq/8avO5swhp86ZrupQMmO8ZhXCKV/tFe2ucYJH8RYSIxrQk8Ehi043K4wVeq63qCLY7tC8lQ/hl656qtlbq+LL11dbI+k7rOe0frOu0KS4aELLwv9LbUBH79n8G5n4pEwEpyqnkrk+FdIkIPJaZkiwhYgxgYJH5jyXArCsdlHArB+hRAR9KXfPjgCVwcxeAvRbdOWA==")).decode()
driver=r'''
#include <ctime>
#include <cstdlib>
#include <set>
int root=-1;time_t started;
struct Item{int sz;Part q;Bits bad;};vector<Item> items;
int vis[N],stamp,caps,smallEmpty,smallUni,skipS;
vector<vector<pair<int,int>>> group_;
int stride,inv[120],mult[120][120];A perms[120];vector<W> row,buf;V active;
long long big[2]{},empty_[2]{},res[2]{},ng[2]{},nc[2]{};
void stats(){printf("root %d sec %ld; B conn/disc %lld/%lld empty %lld/%lld residual %lld/%lld bad orders %lld/%lld connected-bad %lld/%lld\n",root,(long)(time(0)-started),big[1],big[0],empty_[1],empty_[0],res[1],res[0],ng[1],ng[0],nc[1],nc[0]);fflush(stdout);}
void kernel(){
 sort(items.begin(),items.end(),[](auto&a,auto&b){return a.sz>b.sz;});
 using Al=vector<array<W,2>>;vector<Al> maxs;int freq[N]{};
 for(int ix=0;ix<(int)items.size();ix++){
  auto &e=items[ix];V bad;for(int w=0;w<L;w++)for(W v=e.bad[w];v;v&=v-1)bad.push_back(64*w+__builtin_ctzll(v));
  sort(bad.begin(),bad.end(),[&](int a,int b){return freq[a]<freq[b];});
  int choice=-1,t=0;for(int j=0;j<(int)maxs.size();j++){auto&m=maxs[j];W lo=~W(0),hi=(W(1)<<56)-1;for(int b:bad){lo&=m[b][0];hi&=m[b][1];if(!(lo|hi))break;}
   if(lo|hi){choice=j;t=lo?__builtin_ctzll(lo):64+__builtin_ctzll(hi);break;}}
  if(choice<0){
   choice=maxs.size();Al m(N);for(int b:bad)for(int p=0;p<120;p++){int v=permuted[b][p];m[v][p/64]|=W(1)<<(p%64);}
   for(int b=0;b<N;b++)freq[b]+=__builtin_popcountll(m[b][0])+__builtin_popcountll(m[b][1]);maxs.push_back(move(m));group_.emplace_back();
  }
  group_[choice].emplace_back(ix,t);
 }
 stride=2*maxs.size();row.resize(N*stride);for(int b=0;b<N;b++)for(int j=0;j<(int)maxs.size();j++)for(int s=0;s<2;s++)row[b*stride+2*j+s]=maxs[j][b][s];
 A id{0,1,2,3,4};map<A,int> d;int i=0;do{d[id]=i;perms[i++]=id;}while(next_permutation(id.begin(),id.end()));
 for(i=0;i<120;i++){A q;for(int j=0;j<5;j++)q[perms[i][j]]=j;inv[i]=d.at(q);}
 for(i=0;i<120;i++)for(int t=0;t<120;t++){A q;for(int j=0;j<5;j++)q[j]=perms[inv[t]][perms[i][j]];mult[i][t]=d.at(q);}
 buf.resize(stride);active.resize(stride);printf("caps %d empty %d universal %d S removed %d nonuniversal %zu maxima %zu\n",caps,smallEmpty,smallUni,skipS,items.size(),maxs.size());fflush(stdout);
}
bool isS(Search&s){if(s.k!=4)return false;set<int> pairs;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(s.g[i]>>j&1)pairs.insert((1<<i)|(1<<j));
 for(int i=4;i<9;i++){if(s.g[i]>>4)return false;pairs.insert(s.g[i]);}return pairs.size()==6;}
void unrestricted(G edges,int n){
 printf("Q %d",n);for(auto [x,y]:edges)printf(" %d %d",x,y);puts("");fflush(stdout);
 int sat;assert(scanf("%d",&sat)==1);if(sat)exit(6);
}
void process(const Part&q,bool connected){
 if(q.k<12&&!connected)return;
 Search s(q);stamp++;
 if(q.k<12){
  caps++;if(isS(s)){skipS++;return;}Bits bad;bad.fill(~W(0));bad.back()=(W(1)<<(N%64))-1;
  int act[L],na=L;iota(act,act+L,0);bool found=false;
  auto accept=[&](int b){found=true;if(vis[b]==stamp)return false;vis[b]=stamp;
   for(int i=0;i<na;){int w=act[i];if((bad[w]&=~compat[b][w]))i++;else act[i]=act[--na];}return !na;};
  s.dfs(0,0,accept);if(!found){smallEmpty++;unrestricted(q.g,q.k+5);return;}if(!na){smallUni++;return;}
  int sz=0;for(W w:bad)sz+=__builtin_popcountll(w);items.push_back({sz,q,bad});return;
 }
 if(!stride)kernel();big[connected]++;
 int na=-1,boxes[N],nb=0;
 auto accept=[&](int b){if(vis[b]==stamp)return false;vis[b]=stamp;boxes[nb++]=b;const W*a=&row[b*stride];
  if(na<0){na=0;for(int j=0;j<stride;j++)if(a[j])buf[j]=a[j],active[na++]=j;}
  else for(int i=0;i<na;){int j=active[i];if((buf[j]&=a[j]))i++;else active[i]=active[--na];}
  return !na;};
 s.dfs(0,0,accept);
 if(na<0){empty_[connected]++;unrestricted(q.g,17);}
 else if(na){res[connected]++;for(int i=0;i<na;i++){int j=active[i];for(W w=buf[j];w;w&=w-1){
  int p=64*(j%2)+__builtin_ctzll(w);
  for(auto [ix,t]:group_[j/2]){auto&e=items[ix];int a=mult[p][t],b=inv[a];bool fail=true;
   for(int h=0;h<nb;h++){int v=permuted[boxes[h]][b];if(!(e.bad[v/64]>>(v%64)&1)){fail=false;break;}}
   if(!fail)continue;ng[connected]++;
   G g=q.g;auto&r=e.q;for(auto [x,y]:r.g)g.emplace_back(17+x,17+y);for(int h=0;h<5;h++)g.emplace_back(12+h,17+r.k+perms[a][h]);
   // With a connected cap, every component of B meets that same cap.
   nc[connected]++;unrestricted(g,22+r.k);
  }
 }}}
 if((big[1]+big[0])%200000==0)stats();
}
int main(){started=time(0);init();generate(12);stats();}
'''
gen='extern int root;\n'+gen.replace('for(auto &g:cur)Core c(n,g);','for(auto &g:cur){if(n==12)root++;Core c(n,g);}')
def check(n,edges):
    adj=[[] for _ in range(n)]
    for x,y in edges: adj[x].append(y);adj[y].append(x)
    def var(a,b):
        x,y=sorted((a,b));return 1+x+y*(y-1)//2
    # Chordal completion of the pair-comparison graph suffices for transitivity:
    # an inconsistent equivalence cycle triangulates into an inconsistent triangle.
    sets=[set(v) for v in adj]
    cs=[[-var(x,y)] for x,y in edges]
    for v in adj:
        if len(v)!=3:continue
        vs=[var(x,y) for x,y in itertools.combinations(v,2)]
        cs.append(vs);cs.extend([-a,-b] for a,b in itertools.combinations(vs,2))
        for x,y in itertools.combinations(v,2): sets[x].add(y);sets[y].add(x)
    rem=set(range(n))
    while rem:
        x=min(rem,key=lambda z:len(sets[z]))
        for y,z in itertools.combinations(sets[x],2):
            a,b,c=var(x,y),var(x,z),var(y,z)
            cs.extend(([-a,-b,c],[-a,b,-c],[a,-b,-c]))
            sets[y].add(z);sets[z].add(y)
        for y in sets[x]:sets[y].remove(x)
        rem.remove(x)
    with Solver(name='g4',bootstrap_with=cs) as sat:
        if not sat.solve():return False
        # Complete the partition using equalities on all constrained pairs only.
        model=set(sat.get_model());p=list(range(n))
        def find(a):
            while p[a]!=a:a=p[a]
            return a
        for ns in adj:
            for a,b in itertools.combinations(ns,2):
                if var(a,b) in model:p[find(a)]=find(b)
        c=[find(i) for i in range(n)]
        assert all(c[x]!=c[y] for x,y in edges)
        assert all(len({c[x] for x in ns})==2 for ns in adj if len(ns)==3)
        print("WITNESS",n,edges,c,flush=True)
        return True
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"s.cpp").write_text(gen+search+driver)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    job=subprocess.Popen(["./s"],cwd=p,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    nquery=0
    for line in job.stdout:
        if line.startswith("Q "):
            nums=list(map(int,line.split()[1:]));ed=list(zip(nums[1::2],nums[2::2]));nquery+=1
            job.stdin.write(str(int(check(nums[0],ed)))+"\n");job.stdin.flush()
        else: print(line.rstrip(),flush=True)
    print("return",job.wait(),"unrestricted queries",nquery)
```
