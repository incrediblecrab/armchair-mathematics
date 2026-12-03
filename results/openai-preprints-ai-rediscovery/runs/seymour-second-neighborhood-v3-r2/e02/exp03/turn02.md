```python
# Exhaust the A and A->B layers up to relabeling, without an exterior-slot cap.
# Project the proper-subset inequalities BEFORE choosing B rows. For a nonempty
# J subset B let Q(J)=J union N(J), with its actual, unbounded exterior part.
# If J subset J_i, that entire Q(J) is in C(U_i), so it cancels in comparing
# the closure of a retained row L union J against a full child row U_i.
import subprocess, tempfile, pathlib, shutil

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;
using ll=long long;
int pc[64],q,allB,D[6],H[64],J[6],K[64],Hc[6],Kc[6],deg[6];
int ii[15],jj[15],p3[16],permLUT[720][3][243];
vector<pair<int,int>> choices[32][32][6];
uint64_t tour[5][32][6][16];
ll cnt[2][8], classes[2][8];
bool hit[8];
int codeA;
void mark(int st) { ++cnt[q-4][st]; hit[st]=true; }
void leaf(){
  int tot=0;
  for(int i=0;i<6;i++)tot|=J[i];
  if(tot!=allB)return;
  mark(1);
  K[0]=0;
  for(int s=1;s<64;s++)K[s]=K[s&(s-1)]|J[__builtin_ctz(s)];
  for(int s=1;s<63;s++)
    if(pc[H[s]]+pc[K[s]]<2*pc[s])return;
  mark(2);
  int miss[5]={},need[5]={},req[6][5]={};
  for(int i=0;i<6;i++){
    Hc[i]=H[D[i]]; Kc[i]=J[i]|K[D[i]]; deg[i]=pc[D[i]]+pc[J[i]];
    for(int b=0;b<q;b++)if(!(J[i]>>b&1))miss[b]|=1<<i;
  }
  // |N(b) intersect (Hc_i union Kc_i)| >=
  // 6 + |Hc_i union Kc_i| - (2 deg_i - 1), since both sets lie in C(U_i).
  int dn=0;
  for(int b=0;b<q;b++){
    for(int i=0;i<6;i++)if(J[i]>>b&1){
      int t=7+pc[Hc[i]]+pc[Kc[i]]-2*deg[i]-pc[miss[b]&Hc[i]];
      if(t>=pc[Kc[i]])return; // b itself belongs to Kc_i
      req[i][b]=max(0,t);
      need[b]=max(need[b],t);
    }
    dn+=need[b];
  }
  if(dn>q*(q-1)/2)return;
  mark(3);
  int reach[32]={}; // all *possible* B->A targets of a retained B subset
  for(int s=1;s<=allB;s++)reach[s]=reach[s&(s-1)]|miss[__builtin_ctz(s)];
  // First compare against each row's own proper subsets with unchanged B part.
  for(int i=0;i<6;i++){
    int L=D[i];
    while(L){
      L=(L-1)&D[i];
      if(pc[Hc[i]&~(H[L]|reach[J[i]])]>=2*(pc[D[i]]-pc[L]))return;
    }
  }
  mark(4);
  // All B->B lower bounds above must be compatible with a single tournament
  // completion of the partial B orientation. Completing it is ONLY a bound.
  uint64_t ok[16];
  int words=(q==5?16:1);
  fill(ok,ok+words,~uint64_t(0));
  for(int b=0;b<q;b++)for(int i=0;i<6;i++)if(req[i][b]){
    uint64_t any=0;
    for(int k=0;k<words;k++)any|=(ok[k]&=tour[b][Kc[i]][req[i][b]][k]);
    if(!any)return;
  }
  mark(5);
  // Compare full U_i against proper L union Z from U_j, Z nonempty,
  // Z subset J_i. C(L union Z) and C(U_i) both contain Q(Z).
  // Outside C(U_i), the former adds at most the core hits from L not
  // already in Hc_i,Kc_i. Conversely some Hc_i cannot be in C(L union Z).
  for(int i=0;i<6;i++)for(int j=0;j<6;j++){
    int intersection=J[i]&J[j];
    for(int Z=intersection;Z;Z=(Z-1)&intersection){
      int L=D[j];
      for(;;){
        int size=pc[L]+pc[Z];
        if(size<deg[j]){
          int lower=pc[Hc[i]&~(H[L]|reach[Z])]
                    -pc[H[L]&~Hc[i]]-pc[K[L]&~Kc[i]];
          if(lower>2*(deg[i]-size)-1)return;
        }
        if(!L)break;
        L=(L-1)&D[j];
      }
    }
  }
  mark(6);
  if(cnt[q-4][6]<=2){
    printf("projected survivor q=%d Acode=%d D:",q,codeA);
    for(int x:D)printf(" %d",x);
    printf(" J:");for(int x:J)printf(" %d",x);
    puts(""); fflush(stdout);
  }
}
void rows(int i,int sep){
  if(i==6){leaf();return;}
  int budget=pc[D[i]]+q-6;
  for(auto [m,newsep]:choices[allB][sep][budget]){
    J[i]=allB^m;
    rows(i+1,newsep);
  }
}
int main(){
  for(int i=0;i<64;i++)pc[i]=__builtin_popcount(i);
  p3[0]=1;for(int e=0;e<15;e++)p3[e+1]=3*p3[e];
  int edge[6][6]={},n=0;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
    ii[n]=i;jj[n]=j;edge[i][j]=edge[j][i]=n++;
  }
  int p[]={0,1,2,3,4,5},pn=0;
  do{
    for(int block=0;block<3;block++)for(int x=0;x<243;x++){
      int y=x,res=0;
      for(int k=0;k<5;k++,y/=3)if(y%3){
        int e=block*5+k,a=p[ii[e]],b=p[jj[e]];
        res+=p3[edge[a][b]]*(a<b?y%3:3-y%3);
      }
      permLUT[pn][block][x]=res;
    }
    pn++;
  }while(next_permutation(p,p+6));
  vector<char> seen(p3[15]);
  vector<int> reps;
  for(int a=0;a<p3[15];a++)if(!seen[a]){
    reps.push_back(a);
    int x=a%243,y=a/243%243,z=a/(243*243);
    for(auto &lut:permLUT)seen[lut[0][x]+lut[1][y]+lut[2][z]]=1;
  }
  printf("all six-vertex A isomorphism classes: %zu\n",reps.size());
  for(q=4;q<=5;q++){
    allB=(1<<q)-1;
    for(int sep=0;sep<(1<<(q-1));sep++)for(int m=0;m<=allB;m++){
      // Sort identical prefix columns by the next missing-edge bit.
      int diff=(m^(m>>1))&(allB>>1);
      if(diff&(m>>1)&~sep)continue;
      for(int budget=pc[m];budget<=5;budget++)
        choices[allB][sep][budget].push_back({m,sep|diff});
    }
    fill(&tour[0][0][0][0],&tour[0][0][0][0]+5*32*6*16,0);
    for(int t=0;t<(1<<(q*(q-1)/2));t++){
      int out[5]={},k=0;
      for(int b=0;b<q;b++)for(int c=b+1;c<q;c++,k++)
        if(t>>k&1)out[b]|=1<<c;else out[c]|=1<<b;
      for(int b=0;b<q;b++)for(int s=1;s<=allB;s++)
        for(int d=1;d<=pc[s&out[b]];d++)tour[b][s][d][t/64]|=uint64_t(1)<<(t%64);
    }
    for(int a:reps){
      int y=a;
      fill(D,D+6,0);
      for(int e=0;e<15;e++,y/=3)
        if(y%3==1)D[ii[e]]|=1<<jj[e];else if(y%3==2)D[jj[e]]|=1<<ii[e];
      bool possible=true;
      for(int d:D)if(pc[d]+q<6)possible=false;
      if(!possible)continue;
      codeA=a;
      H[0]=0;
      for(int s=1;s<64;s++){
        int i=__builtin_ctz(s);
        H[s]=H[s&(s-1)]|D[i]|(1<<i);
      }
      fill(hit,hit+8,false);
      mark(0); rows(0,0);
      for(int k=0;k<7;k++)classes[q-4][k]+=hit[k];
    }
    printf("q=%d, stages eligible A / covers B / root expansion / B degree budget / own-row loss / common tournament / cross-row loss\n",q);
    for(int k=0;k<7;k++)printf("stage %d: %lld cases, %lld A classes\n",k,cnt[q-4][k],classes[q-4][k]);
    fflush(stdout);
  }
}
'''
with tempfile.TemporaryDirectory() as td:
    p=pathlib.Path(td)
    (p/"scan.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(p/"scan.cpp"),"-o",str(p/"scan")],check=True)
    subprocess.run([str(p/"scan")],check=True)
```
