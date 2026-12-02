```python
import subprocess, tempfile
from pathlib import Path

# Exact PB elimination: branch on five-coordinate section member bits up to
# permutations. At each leaf eliminate m,z by their optimum (the actual traces).
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using U=uint32_t;
using L=int64_t;
U bit(int i){return U(1)<<i;}
int pc(U v){return __builtin_popcount(v);}
int lo(U v){return __builtin_ctz(v);}
U cmpb[32],up[32],level[4],real[32][8];
vector<U> ac;
void gen(U pool,U a){
    ac.push_back(a);
    while(pool){
        int i=lo(pool);pool^=bit(i);
        gen(pool&~cmpb[i],a|bit(i));
    }
}
struct Sec{U f[8]={}, plus0=0, full=0, forb=0; int size=0;};
struct Res{
    L leaves=0,total=0,hits=0,atmin=0;
    int best=9999,by[36],hitsize[36]={};
    array<U,4> witness{};
    Res(){fill(by,by+36,9999);}
    void add(int d,int n,int mult,U a,U b,U c,U e){
        ++leaves;total+=mult;
        if(d<=-14){hits+=mult;hitsize[n]=1;}
        by[n]=min(by[n],d);
        if(d<best){best=d;atmin=0;witness={a,b,c,e};}
        if(d==best)atmin+=mult;
    }
    void report(int pin){
        vector<int> fam;
        for(int i=0;i<4;i++)for(U v=witness[i];v;v&=v-1)
            fam.push_back(32*i+lo(v));
        int h[8]={};
        for(int s=0;s<128;s++){
            bool tr[128]={};
            for(int x:fam)tr[s&x]=true;
            if(count(tr,tr+128,true)==(1<<pc(s)))h[pc(s)]++;
        }
        for(int x:fam)for(int y:fam)assert(x==y||(x&y)!=x);
        assert(find(fam.begin(),fam.end(),pin)!=fam.end());
        assert(105*h[0]+90*h[1]+70*h[2]+42*h[3]-105*int(fam.size())==best);
        printf("pin=%d PB leaves=%lld labeled=%lld D<=-14=%lld min=%d labeled_at_min=%lld\n",
            pin,(long long)leaves,(long long)total,(long long)hits,best,(long long)atmin);
        printf("min by |A|:");for(int i=1;i<=35;i++)if(by[i]!=9999)printf(" %d:%d",i,by[i]);
        printf("\nminimizer masks:");for(int x:fam)printf(" %d",x);
        printf("; direct h:");for(int x:h)printf(" %d",x);puts("");fflush(stdout);
    }
};
int main(){
    for(int x=0;x<32;x++)for(int y=0;y<32;y++){
        if((x&y)==x)up[x]|=bit(y);
        if((x&y)==x||(x&y)==y)cmpb[x]|=bit(y);
    }
    gen(~U(0),0);sort(ac.begin(),ac.end());
    int N=ac.size();assert(N==7581);
    for(int s=0;s<32;s++)if(pc(s)<=3){
        level[pc(s)]|=bit(s);
        int p=0;
        for(int t=0;t<=s;t++)if((t&s)==t){
            for(int x=0;x<32;x++)if((x&s)==t)real[s][p]|=bit(x);
            p++;
        }
    }
    vector<Sec> tab(N);
    for(int i=0;i<N;i++){
        auto &q=tab[i];q.size=pc(ac[i]);
        for(U v=ac[i];v;v&=v-1)q.forb|=up[lo(v)];
        for(int s=0;s<32;s++)if(pc(s)<=3)
            for(int p=0;p<8;p++)
                if(p>=(1<<pc(s))||(ac[i]&real[s][p]))q.f[p]|=bit(s);
        q.plus0=q.f[1]&q.f[2]&q.f[3]; // full on <=2 lower coordinates after adding 0
        q.full=q.plus0&q.f[0];          // full on <=2 lower coordinates
    }
    vector<array<int,120>> im(N);
    array<int,5> perm={0,1,2,3,4};int pi=0;
    do{
        int move[32]={};
        for(int x=0;x<32;x++)for(int j=0;j<5;j++)if(x&bit(j))move[x]|=bit(perm[j]);
        for(int i=0;i<N;i++){
            U v=0;for(U k=ac[i];k;k&=k-1)v|=bit(move[lo(k)]);
            int z=lower_bound(ac.begin(),ac.end(),v)-ac.begin();assert(z<N&&ac[z]==v);
            im[i][pi]=z;
        }
        pi++;
    }while(next_permutation(perm.begin(),perm.end()));
    Res one,two;
    for(int i=0;i<N;i++){
        if((ac[i]&1)||*min_element(im[i].begin(),im[i].end())!=i)continue;
        const Sec &a=tab[i];vector<int> stab,bs,cs;
        for(int p=0;p<120;p++)if(im[i][p]==i)stab.push_back(p);
        for(int j=0;j<N;j++)if(!(ac[j]&a.forb)){
            bs.push_back(j);
            if(!(ac[j]&1))cs.push_back(j);
        }
        for(int j:bs){
            int stab2=0;bool rep=true;
            for(int p:stab){
                if(im[j][p]<j){rep=false;break;}
                if(im[j][p]==j)stab2++;
            }
            if(!rep)continue;
            int mult=120/stab2;
            const Sec &b=tab[j];U ab[8];
            for(int p=0;p<8;p++)ab[p]=a.f[p]|b.f[p];
            U abFull=ab[0]&ab[1]&ab[2]&ab[3];
            U sh=ab[1]&ab[2]&ab[3]&ab[4]&ab[5]&ab[6]&ab[7];
            // Singleton pin: sections (a,b,{0},empty).
            U six=a.plus0&b.full;
            U seven=abFull&1;
            int n=1+a.size+b.size;
            int h1=pc(sh&level[1])+int(six&1)+int(seven&1);
            int h2=pc(sh&level[2])+pc(six&level[1]);
            int h3=pc(sh&level[3])+pc(six&level[2]);
            one.add(105*(1-n)+90*h1+70*h2+42*h3,n,mult,ac[i],ac[j],1,0);
            if(ac[j]&1)continue;
            // Pair pin: sections (a,b,c,{0}). Both high coordinates plus
            // any lower coordinate cannot be shattered: section 11 is fixed.
            for(int k:cs){
                const Sec &c=tab[k];
                U low=~U(0);
                for(int p=1;p<8;p++)low&=(ab[p]|c.f[p]);
                U u=b.plus0;
                for(int p=0;p<4;p++)u&=(a.f[p]|c.f[p]);
                U v=abFull&c.plus0;
                int t1=pc(low&level[1])+int(u&1)+int(v&1);
                int t2=pc(low&level[2])+pc(u&level[1])+pc(v&level[1])
                       +(a.size&&b.size&&c.size);
                int t3=pc(low&level[3])+pc(u&level[2])+pc(v&level[2]);
                int size=n+c.size;
                two.add(105*(1-size)+90*t1+70*t2+42*t3,size,mult,ac[i],ac[j],ac[k],1);
            }
        }
    }
    assert(one.total==7828353 && two.total==19032919895LL);
    one.report(64);two.report(96);
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p/'fiber.cpp').write_text(src)
    subprocess.run(['c++','-O3','-march=native','-std=c++17',str(p/'fiber.cpp'),'-o',str(p/'fiber')],check=True)
    subprocess.run([str(p/'fiber')],check=True,timeout=275)
```
