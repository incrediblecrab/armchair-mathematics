```python
from pathlib import Path
from subprocess import run, TimeoutExpired

w = Path("three-port-itl868_h").resolve()
assert (w / "bases.txt").is_file()
canon = (w / "bases.cpp").read_text().split("int main(")[0]
canon = canon.replace("Canon(const G& h):g(h)", "Canon(const G& h,int root):g(h)")
old = "A c{};int k=compress(key,c);rec(c,k);"
assert canon.count(old) == 1
canon = canon.replace(old, "A c{};for(int i=0;i<n;i++)c[i]=(i!=root);rec(c,2);")
src = r'''
#include <cassert>
#include <set>
#include <string>
using U=unsigned;
using S=array<uint64_t,77>; // 17^3 possible ordered signatures
int p[3], ok[8][8], deltaB[8];
U full, nb[16], ball[4][16];
int16_t memo[65536];

int portbits(U x){
 return ((x>>p[0])&1) | (((x>>p[1])&1)<<1) | (((x>>p[2])&1)<<2);
}
U neighbors(U x){
 U y=0;
 for(;x;x&=x-1)y|=nb[idx(x)];
 return y;
}
int projections(U removed){
 int16_t& cached=memo[removed];
 if(cached>=0)return cached;
 U residual=full&~removed, unseen=residual;
 int allowed=0, high=portbits(removed);
 for(int b=0;b<8;b++)if(!(high&b))allowed|=1<<b;
 while(unseen){
   U front=unseen&-unseen, side[2]={front,0};
   unseen^=front;
   int t=0;
   while(front){
     U y=neighbors(front)&residual;
     if(y&side[t])return cached=0;
     front=y&unseen;unseen^=front;t^=1;side[t]|=front;
   }
   allowed&=ok[portbits(side[0])][portbits(side[1])];
 }
 return cached=allowed;
}
struct Packing{U mask;array<int,3> dist;};
void generate(int k,U avail,U used,vector<Packing>& out){
 Packing s{used,{}};
 for(int i=0;i<3;i++){
   int d=0;while(d<k && !(used&ball[d][p[i]]))d++;
   s.dist[i]=d;
 }
 out.push_back(s);
 while(avail){
   U one=avail&-avail;avail^=one;
   generate(k,avail&~ball[k][idx(one)],used|one,out);
 }
}
S signatures(){
 for(int v=0;v<n;v++){
   ball[0][v]=1u<<v;
   for(int k=1;k<=3;k++)ball[k][v]=ball[k-1][v]|neighbors(ball[k-1][v]);
 }
 vector<Packing> cs,ds;
 generate(2,full,0,cs);generate(3,full,0,ds);
 fill(memo,memo+(1<<n),int16_t(-1));
 S ans{};
 for(auto& c:cs)for(auto& d:ds)if(!(c.mask&d.mask)){
   int allow=projections(c.mask|d.mask);
   if(!allow)continue;
   int base=0;
   for(int i=2;i>=0;i--){
     int a=c.dist[i],b=d.dist[i];
     int code=!a?12+b-1:!b?15+a-1:(a-1)*3+b-1;
     base=17*base+code;
   }
   for(U x=allow;x;x&=x-1){
     int z=base+deltaB[idx(x)];
     assert(z>=0&&z<4913);
     ans[z/64]|=uint64_t(1)<<(z%64);
   }
 }
 return ans;
}
int main(int argc,char**argv){
 for(int e=0;e<8;e++)for(int o=0;o<8;o++)for(int b=0;b<8;b++)
   if((!(b&e)&&(b&o)==o)||((b&e)==e&&!(b&o)))ok[e][o]|=1<<b;
 for(int b=0;b<8;b++)deltaB[b]=6*((b&1)+17*((b>>1)&1)+289*((b>>2)&1));
 int target=stoi(argv[2]),baseid=0,raw=0,reps=0,skipped=0,empty=0,lo=4914,hi=0;
 ifstream in(string(argv[1])+"/bases.txt");
 ofstream out(string(argv[1])+"/sigs"+to_string(target)+".bin",ios::binary);
 assert(in&&out);
 int aut;
 while(in>>n>>aut){
   G g{};for(int i=0;i<n;i++)in>>g[i];if(n!=target)continue;
   set<G> seen;
   for(int root=0;root<n;root++){
     full=((1u<<n)-1)^(1u<<root);
     for(int i=0;i<n;i++)nb[i]=g[i]&full;
     U reached=full&-full;
     while(true){U y=reached|neighbors(reached);if(y==reached)break;reached=y;}
     if(reached!=full){skipped++;continue;}
     raw++;
     if(!seen.insert(Canon(g,root).best).second)continue;
     int k=0;for(U x=g[root];x;x&=x-1)p[k++]=idx(x);
     assert(k==3);
     S s=signatures();int size=0;
     for(auto word:s)size+=__builtin_popcountll(word);
     assert(!(s.back()>>49)); // 4913 = 76*64 + 49
     lo=min(lo,size);hi=max(hi,size);empty+=!size;reps++;
     uint32_t adj=((nb[p[0]]>>p[1])&1) | (((nb[p[0]]>>p[2])&1)<<1)
                  | (((nb[p[1]]>>p[2])&1)<<2);
     uint32_t header[3]={uint32_t(baseid),uint32_t(root),adj};
     out.write((char*)header,sizeof(header));out.write((char*)s.data(),sizeof(s));
   }
   baseid++;
 }
 out.close();assert(out);
 cout<<"n="<<target<<" bases="<<baseid<<" connected deletions="<<raw
     <<" disconnected deletions="<<skipped<<" connected root orbits="<<reps
     <<" signature size range=["<<lo<<","<<hi<<"] empty="<<empty<<endl;
}
'''
(w / "profiles.cpp").write_text(canon + src)
run(["g++", "-std=c++17", "-O3", str(w/"profiles.cpp"), "-o", str(w/"profiles")], check=True)
import time
start = time.monotonic()
for n in range(4,17,2):
    try:
        run([str(w/"profiles"), str(w), str(n)], check=True,
            timeout=max(1, 260-(time.monotonic()-start)))
    except TimeoutExpired:
        print("incomplete order:", n, flush=True)
        break
print("seconds:", round(time.monotonic()-start,2))
```
