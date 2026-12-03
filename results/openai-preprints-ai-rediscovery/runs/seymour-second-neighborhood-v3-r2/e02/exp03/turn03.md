```python
# Can the successful mask projection be compressed to a proof over just
# the *number* of missing A->B arcs in each row? Keep the loss inequality
# for full A rows, then sum the B degree constraints of one child.
import pathlib, subprocess, tempfile, shutil
src = r'''
#include <algorithm>
#include <cstdio>
#include <vector>
#include <cstdint>
using namespace std;
int pc[64], p3[16], ei[15],ej[15], edge[6][6],lut[720][3][243];
int q,g,A[6],H[64],m[6],e[6],aCode,score[6];
long long stages[2][6],classes[2][6];bool occ[6];
long long bymin[2][3][6];
void mark(int k){
 stages[q-4][k]++;occ[k]=true;
 bymin[q-4][*min_element(score,score+6)][k]++;
}
void process(){
 mark(0);
 int full=0, colbudget=q*(q-1)/2;
 for(int i=0;i<6;i++)if(!m[i])full|=1<<i;
 // When retaining all J_i and just L from D_i, none of the B rows
 // can reach a full A row. Thus its loss from H[D_i] is forced.
 for(int i=0;i<6;i++){
   for(int L=(A[i]-1)&A[i];;L=(L-1)&A[i]){
     if(pc[H[A[i]]&full&~H[L]]>=2*(score[i]-pc[L]))return;
     if(!L)break;
   }
 }
 mark(1);
 int bounds[6]={};
 for(int i=0;i<6;i++){
   int j=q-m[i], minmiss=m[i], h=pc[H[A[i]]];
   for(int a=0;a<6;a++)if(A[i]>>a&1)minmiss=min(minmiss,m[a]);
   // Suppose k B targets are absent from K_i=J_i union J(D_i).
   // For b in J_i, degree 6 and gap_i>=1 require
   //   |N(b) intersect K_i| + |N(b) intersect H_i|
   //       >= h + 1 - g - k - 2*e_i.
   // Sum over b; B->A terms are bounded target-by-target by miss counts,
   // B->B terms by the number of orientable pairs incident with J_i.
   bool ok=false;
   for(int k=0;k<=minmiss;k++){
     int capA=0;
     for(int a=0;a<6;a++)if(H[A[i]]>>a&1)
       capA+=min(j,m[a]-((A[i]>>a&1)?k:0));
     int capB=j*(j-1)/2+j*(q-k-j);
     int need=j*(h+1-g-k-2*e[i])-capA;
     if(need<=capB){ok=true;break;}
   }
   if(!ok)return;
   bounds[i]=max(0,pc[H[A[i]]&full]+1-g-minmiss-2*e[i]);
 }
 mark(2);
 // All j columns in J_i must have internal B outdegree >= bounds[i].
 // Sort a hypothetical B tournament score sequence; any partial
 // orientation can be completed for this upper-capacity test.
 int lb[5]={};
 for(int i=0;i<6;i++)for(int b=m[i];b<q;b++)lb[b]=max(lb[b],bounds[i]);
 int sum=0;
 for(int b=q-1;b>=0;b--){
   sum+=lb[b];
   if(sum>colbudget-b*(b-1)/2)return;
 }
 mark(3);
 // Replace the column masks by 6-bit types, one at a time. For each
 // type M={i:b is not in J_i}, calculate a per-column degree lower
 // bound. For K_i use its actual missing columns if known all-full,
 // else its worst possible (largest) missing-column count.
 int need[64]={},allowed=0,missmask=63^full;
 for(int s=0;s<64;s++)if((s&full)==0 && s!=63){
   for(int i=0;i<6;i++)if(!(s>>i&1)){
     int k=m[i];
     for(int a=0;a<6;a++)if(A[i]>>a&1)k=min(k,m[a]);
     need[s]=max(need[s],pc[H[A[i]]&~s]+1-g-k-2*e[i]);
   }
 }
 // Fraction-free separable relaxation: distribute total cost of all
 // miss bits via integer multipliers lambda_i and sum q independent
 // identical column minima. Try penalties in {-1,0,1,2}.
 int active[6],na=0;
 for(int i=0;i<6;i++)if(m[i])active[na++]=i;
 bool killed=false;
 for(int pat=0;pat<(1<<(2*na));pat++){
   int lambda[6]={},offset=0;
   for(int a=0;a<na;a++){
     int i=active[a];lambda[i]=((pat>>(2*a))&3)-1;
     offset+=lambda[i]*m[i];
   }
   int best=99;
   for(int s=missmask;;s=(s-1)&missmask){
     if(s!=63 && need[s]<q){
       int c=need[s];for(int i=0;i<6;i++)if(s>>i&1)c+=lambda[i];
       best=min(best,c);
     }
     if(!s)break;
   }
   if(q*best-offset>colbudget){killed=true;break;}
 }
 if(killed)return;
 mark(4);
 if(stages[q-4][4]<=10){
   printf("survivor q=%d A=%d rows:",q,aCode);
   for(auto a:A)printf(" %d",a);
   printf("; missing counts:");for(auto x:m)printf(" %d",x);puts("");
 }
}
void recurse(int i){
 if(i==6){process();return;}
 for(m[i]=0;m[i]<=score[i]-g;m[i]++){
   e[i]=score[i]-g-m[i];
   recurse(i+1);
 }
}
int main(){
 for(int i=0;i<64;i++)pc[i]=__builtin_popcount(i);
 p3[0]=1;for(int e=0;e<15;e++)p3[e+1]=3*p3[e];
 int n=0;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
   ei[n]=i;ej[n]=j;edge[i][j]=edge[j][i]=n++;
 }
 int p[]={0,1,2,3,4,5},pn=0;
 do{
   for(int k=0;k<3;k++)for(int x=0;x<243;x++){
     int y=x,res=0;
     for(int t=0;t<5;t++,y/=3)if(y%3){
       int a=p[ei[5*k+t]],b=p[ej[5*k+t]];
       res+=p3[edge[a][b]]*(a<b?y%3:3-y%3);
     } lut[pn][k][x]=res;
   }pn++;
 }while(next_permutation(p,p+6));
 vector<char> seen(p3[15]);vector<int> reps;
 for(int a=0;a<p3[15];a++)if(!seen[a]){
   reps.push_back(a);
   for(auto& L:lut)seen[L[0][a%243]+L[1][a/243%243]+L[2][a/(243*243)]]=1;
 }
 for(q=4;q<=5;q++){
   g=6-q;
   for(int a:reps){
     aCode=a;
     fill(A,A+6,0);int y=a;
     for(int z=0;z<15;z++,y/=3){
       if(y%3==1)A[ei[z]]|=1<<ej[z];
       if(y%3==2)A[ej[z]]|=1<<ei[z];
     }
     for(int i=0;i<6;i++)score[i]=pc[A[i]];
     if(*min_element(score,score+6)<g)continue;
     H[0]=0;
     for(int s=1;s<64;s++)H[s]=H[s&(s-1)]|A[__builtin_ctz(s)]|(s&-s);
     fill(occ,occ+6,false);recurse(0);
     for(int t=0;t<5;t++)classes[q-4][t]+=occ[t];
   }
   for(int t=0;t<5;t++)printf("q=%d stage=%d configurations=%lld Aclasses=%lld min1=%lld min2=%lld\n",
     q,t,stages[q-4][t],classes[q-4][t],bymin[q-4][1][t],bymin[q-4][2][t]);
   fflush(stdout);
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    p=pathlib.Path(td)
    (p/"compress.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(p/"compress.cpp"),"-o",str(p/"compress")],check=True)
    subprocess.run([str(p/"compress")],check=True)
```
