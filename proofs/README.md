# Lean 4 · 证明笔记 · Proof Notes

**James Junhao Zhang** · 项目发起与发布 · Project initiator and publisher

证明推导与 Lean 4 形式化由 OpenAI Codex 完成。公开笔记未经同行评审，不主张优先权。

Proof development and Lean 4 formalization by OpenAI Codex. These public notes have no peer review or priority claim.

各工程相互独立，均附带中文和英文说明、Lean 源码及复核记录。具体步骤见各目录的 verification.txt，A403651 另附 Reproduce.md。工具链和 mathlib 依赖需另行安装。

Each directory is a standalone project with a Chinese and an English note, source and verification record. Follow verification.txt in that directory. A403651 also includes Reproduce.md. The toolchain and mathlib dependencies are separate downloads.

## 目录 · Contents

**01 · A393170**  
哪些改动会保留模 4 的余数？  
Which changes preserve every residue?

**02 · A401850**  
格点正三角形的个数为何总是八的倍数？  
Why do lattice triangles come in multiples of eight?

**03 · A403651**  
贪心序列里为什么会出现斐波那契数？  
Why does a greedy sequence count in Fibonacci numbers?

**04 · BoundedGaps**  
允许负系数，贪心序列的间隙仍然有界  
Bounded gaps for signed greedy sequences

**05 · GapAutomatic**  
只读数字，就能判断一个数是否入选  
How a finite machine reads the greedy set

**06 · MultiGaps**  
多条规则同时生效，间隙还会有界吗？  
Bounded gaps for several signed forms

**07 · ThreeGaps**  
为什么最多连跳两个数？  
Why can only two numbers in a row be skipped?

**08 · Residue28**  
为什么 32n + 28 总会入选？  
Why is 32n + 28 always selected?

**09 · ForcedWindow**  
一个间隙，为什么能决定附近 18 个位置？  
One gap determines eighteen positions

**10 · LagBalance**  
一道反射恒等式，控制所有固定距离的误差  
A reflection identity for every positive lag

**11 · LagAutomatic**  
只读下标的二进制，就能算出误差  
A finite machine for the error term

**12 · ProgressionSums**  
三个位置，同一余数，误差仍有界  
Three positions, one residue, bounded error

**13 · BackwardPair**  
把间距写成一行，周期就显现了  
A reversible rule for greedy gaps

**14 · ForwardWindows**  
把每个跳过的距离加起来  
Adding up the skipped distances

**15 · ResiduePivot**  
一个余数限制了所有间距  
One residue bounds every gap

**16 · DyadicWord**  
从最长间距读出最短周期  
The longest gap reveals the least period

**17 · ChebyshevBlocks**  
取一半，空一半  
Take half a row, skip half a row

**18 · ChebyshevExit**  
分块规律在哪里第一次失效？  
Where does the block pattern first fail?

**19 · LateWindows**  
一个余数解释迟来的偏离  
A remainder predicts late deviations

**20 · AdjacentTrap**  
相邻距离何时锁定周期  
When do adjacent lags become periodic?

**21 · MixedScales**  
两种尺度，一台读数器  
Two scales, one digit reader

**22 · SpectralDrift**  
误差每次多出一  
An error that gains one at every step

**23 · ReciprocalRows**  
倒数系数把根留在圆上  
Reciprocal coefficients keep the roots on the circle

**24 · SquareRows**  
数正方形，得到单位圆  
Counting squares leads to a circle

**25 · MissingPartners**  
永远配不上的平方数与三角数  
When squares and triangles cannot pair

**26 · LeastPermanent**  
让积和式最小的对角线顺序  
A minimizing order for the Hessenberg permanent

**27 · ZagierPairs**  
为什么约化二次型恰好占一半  
Why exactly half the divisor pairs give reduced forms

**28 · ConjugateSums**  
一个共轭数算出三个小数部分之和  
Three fractional-part sums from one conjugate

**29 · DiagonalPath**  
把四阶递推写成相邻两项之差  
A fourth-order recurrence by telescoping

**30 · ShiftedRow**  
抬高五阶，消去六行二项式  
Raise the top index to telescope six binomial rows

**31 · HarmonicMirror**  
调和数的镜像与杨辉三角  
Harmonic numbers reflected across Pascal’s triangle

**32 · BinaryReflections**  
二进制反转为何锁定首尾  
How binary reversal forces the first and last bits

**33 · NeighborStates**  
零何时需要独立的状态？  
When does zero need its own state?

**34 · DivisorLayers**  
一层从哪个约数开始？  
Which divisor starts a layer?

**35 · StaggeredDivisors**  
两列约数错开一格  
Two rows, one step apart

**36 · StackSplit**  
取走顶板上的一格  
Remove one cell from the top board

**37 · GridCircles**  
两排格点能确定多少个圆？  
How many circles do two rows determine?

**38 · PositiveStairs**  
相邻两行相加，符号就消失了  
Add two rows and the signs disappear

**39 · ThirdColumn**  
把一长列二项式消到只剩末端  
A binomial sum collapses at the boundary

**40 · EulerNeighbors**  
让相邻两项消掉虚数  
Two neighbors eliminate the imaginary unit

**41 · TwinFractions**  
两种连分式为何逐项相同？  
Why do two continued fractions agree?

**42 · WeightedEuler**  
多出来的一半从哪里来？  
Where does the factor one-half come from?

**43 · FishburnPairs**  
给偶数阶矩阵添一行  
Add a row to an even triangle

**44 · FishburnFractions**  
六个连分式，一次矩阵拆分  
Six continued fractions from one matrix split

**45 · PolygonMerge**  
两列多边形数怎样插队  
How polygonal numbers interleave

**46 · DivisorInjection**  
两道除数和之间的直接注入  
A direct injection between two divisor sums

**47 · MobiusRows**  
在 1 和 −1 处读莫比乌斯三角表  
Two evaluations of a Möbius row

**48 · NarayanaBridge**  
一个三角阵，两个证明和一处修正  
One triangle, two proofs and a correction

**49 · LeastRectangle**  
从分拆里切出一个矩形  
Cutting a rectangle from a partition

**50 · BarredFractions**  
连分式在哪一项开始出错  
The first coefficient missed by a continued fraction

**51 · EntangledWords**  
在第一个不共用字母的地方切开  
Cut at the first letter-disjoint boundary

**52 · SquareFactorials**  
三角阵求逆，幂级数取倒数  
Inverting a triangle by reciprocating a series

**53 · RootExpansion**  
单位根上的两道等式，缺了哪个条件  
Two identities at roots of unity and a missing hypothesis

**54 · RigidRows**  
给每个极大元素留一个位置  
Marking every maximal element

**55 · ReversedGrid**  
把取整方格的列反过来  
Reverse the columns of the ceiling sum

**56 · StirlingTail**  
删掉第一块，留下最后的单点  
Delete the first block, keep the last singleton

**57 · OddLambert**  
一个奇因子，三条朗伯级数  
One odd divisor, three Lambert series

**58 · HookSeries**  
把两次二项式变换放进一列  
Two binomial transforms in one column

**59 · TwinRadicals**  
两个根式来自同一次换元  
Two radicals from one substitution

**60 · PairedDivisors**  
两条双边级数，一对互补因子  
Two bilateral series, one divisor pair

**61 · WallFraction**  
连分式从哪一项开始  
Where the continued fraction starts

**62 · HalfAnimals**  
有向动物与一维禁距  
Directed animals and forbidden distances

**63 · TangentSquare**  
正切平方的连分式  
A continued fraction for the tangent squared

**64 · RisingPairs**  
添一列，消一项  
Add a column, cancel a term

**65 · TernarySquare**  
一个平方读出两条模三规律  
Two residue laws from a single square

**66 · DoubleOrbit**  
模九只留下二的幂  
Only powers of two survive modulo nine

**67 · StripedBoard**  
条纹棋盘上的最优配对  
An optimal pairing on a striped board

**68 · OddRulers**  
两把奇数尺合成一列多边形数  
Two odd rulers for a polygonal union

**69 · ListFraction**  
排列列表的连分式，截断后差多少  
A continued fraction for permutation lists, with its error

**70 · ForkTotals**  
两种分叉，三条公式  
Two orientations, three formulas

**71 · OddSquares**  
连分式里的奇数平方从哪里来  
Why odd squares appear in the fraction

**72 · TopologyMoments**  
一个几何级数分成两半  
One geometric series in two halves

**73 · ProperTau**  
为什么只有 12 恰好相等  
Why equality occurs only at 12

**74 · TriangleShift**  
三角数平移与上界的逆命题  
Triangular shifts and the converse to a bound

**75 · TriangleDifferences**  
从第三行开始，整张差分表隔行翻倍  
Every other difference row doubles from order two

**76 · CircleLayers**  
一圈格点，四份三角数  
One lattice shell, four copies of a triangular sum

**77 · CubicDigits**  
超几何平方里的四进制数字  
Base-four digits in a hypergeometric square

**78 · TwoExpansions**  
一个分母，两种二项式和  
One denominator, two binomial sums

**79 · HexagonQuotient**  
相邻两列消去两个分母  
Two neighboring columns remove both denominators

**80 · CatalanParity**  
第 2048 项推翻了一个奇偶猜想  
A parity conjecture fails at index 2048

**81 · PartialMaps**  
差分为何能数偏函数  
Why differences count partial maps

**82 · OddHarmonics**  
分母猜测背后的等式  
The identity behind a denominator conjecture

**83 · BlockPeriods**  
非交叉分拆的素数周期  
Prime periods for noncrossing partitions

**84 · LatinHalves**  
拉丁方的半边计数  
Counting half a Latin square

**85 · XorWalk**  
三条异或道路为何都能走遍自然数  
Three greedy XOR walks visit every natural number

**86 · LastSuffix**  
从左改一位，何时需要添一位  
When does a leftmost digit walk need a new place?

**87 · CyclicArea**  
圆内接四边形的周长为何是偶数  
Why a cyclic perimeter must be even

**88 · TriangularReturn**  
三角数第一次同余时能差多少  
The first collision of triangular residues

**89 · AffineKernel**  
周期序列恰有两排状态  
Exactly two rows of states

**90 · SparseComplement**  
稀疏的空位决定三阶差分  
Sparse omissions determine the third differences

**91 · TwoSubscripts**  
两个下标与四组精确值域  
Two subscripts and four exact ranges

**92 · CorrectedShifts**  
猜想 6 的两个平移量  
Two shifts in Conjecture 6

**93 · TripleRows**  
从每七个数里抽出一个  
Removing one number from each block of seven

**94 · AlternatingMex**  
误差趋于无穷，倍数却趋于常数  
A diverging error and a convergent ratio

**95 · SwitchPoints**  
为什么恰在七的倍增点转向  
Why the turns occur at doublings of seven

**96 · RankSeries**  
两个极限与一处小数勘误  
Two limits and a misplaced digit

**97 · FourthRatios**  
多加一个互补项，两个极限交换大小  
An extra complementary term reverses the order of two limits

**98 · ThirdTurns**  
三个比值极限的乘积是八  
Three ratio limits with product eight

**99 · TripleScale**  
减去互补项时，两个极限都需要修正  
Subtracting the complementary term changes both predicted limits

**100 · DoubleCycles**  
几何平均数两侧的奇偶极限  
Parity limits on opposite sides of the geometric mean

**101 · TranslatedLimits**  
两道题为何给出完全相同的极限  
Why two recurrences have exactly the same limits

**102 · DigitTransfer**  
把一单位移到上一位  
Move one unit to the next digit

**103 · DivisorStars**  
一个顶点就够了  
One vertex suffices

**104 · TrianglePowers**  
同一个递推的三次与四次幂  
Cubes and fourth powers of one recurrence

**105 · ScaledTriangle**  
三条生成函数只需一次递降  
One descent for three generating functions

**106 · ExcessParts**  
为什么互素分拆的行尾会稳定  
Why the tails of coprime partition rows stabilize

**107 · CoprimeWords**  
用一阶差分给互素分拆排座位  
From partitions to ordered parts by first differences

**108 · BallotDiagonals**  
五条斜线背后的一个公式  
One formula behind five diagonals

**109 · TwinBoxes**  
两个盒子为什么多出一项  
The extra term for two boxes

**110 · TelephonePeriod**  
每个正整数都是一个最终周期  
Every positive modulus is an eventual period

**111 · HardyNumerator**  
一个分子为什么成了另一个分母  
How one numerator becomes another denominator

**112 · SignedFaces**  
每根轴有三种选择  
Three choices per axis

**113 · FloorSquares**  
平方取整只需一个分界点  
One threshold for the floors of squares

**114 · SineEndpoints**  
正弦波两端的取整方向  
Which way to round on a sine wave

**115 · CatalanWindows**  
卡塔兰数的第二位，为什么越连越长  
Why runs of the second Catalan bit grow longer

**116 · FactorialCoins**  
进一次位，少用两枚  
A carry saves two coins

**117 · FourthPowers**  
消去卡塔兰级数，只剩四次幂  
Eliminating the Catalan series leaves a fourth power

**118 · PascalEdges**  
杨辉三角换了边界，为什么出现斐波那契数  
Why new Pascal boundaries bring in Fibonacci numbers

**119 · AlternateEdges**  
十个隔行公式与一个不变量  
Ten alternate-row identities and one invariant

**120 · RootGrowth**  
取整的平方根如何长成立方  
How a rounded square root gives cubic growth

**121 · StrideEdges**  
跨三行与跨五行的十二条公式  
Twelve identities from strides of three and five

**122 · CentralPaths**  
中心两数之差，原式多走了两步  
A two-step correction at the centre

**123 · MarkedPairs**  
相邻的两个零，为什么给出斐波那契卷积  
Why one adjacent zero pair gives a Fibonacci convolution

**124 · BitCycles**  
二进制重排遗漏了无穷多个三周期  
Infinitely many missing three-cycles in a binary sorting map

**125 · BitDescent**  
二进制重排的全部最终循环  
The eventual cycles of the binary sorting map

**126 · PascalDepth**  
帕斯卡三角形的深度模十二余六  
Pascal depths are six modulo twelve after the first two

**127 · SecantShift**  
随下标奇偶切换的整除律  
A divisibility rule switching with parity

**128 · RoundRobin**  
轮流折叠的两个生成函数  
Two generating functions for round-robin folding

**129 · HeronSplit**  
圆内接四边形的整数面积为何是六的倍数  
When the integer area of a cyclic quadrilateral is divisible by six

**130 · HalfResidues**  
两列余数，哪些位置等于一  
Where two sequences of remainders equal one

**131 · ResidueSeries**  
四步平移给出两条余数生成函数  
A four-step shift for two remainder series

**132 · SquareBarrier**  
给三次式加一，就能排除平方数  
Add one to the cubic to rule out squares

**133 · FibObstruction**  
斐波那契数的三平方障碍  
A three-square obstruction for Fibonacci numbers

**134 · BitDeficit**  
二进制里每个 1 都留下一份差额  
A unit of deficit for every one-bit

**135 · FullBlocks**  
差额恰好为二的全部位置  
All positions of deficit two

**136 · PascalSlices**  
帕斯卡差分金字塔的切片  
Slices of Pascal’s difference pyramid

**137 · ReverseRows**  
倒排三角形的双变量生成函数  
A bivariate generating function for reversed rows

**138 · HalfVisits**  
第 99 项为何第一个越过平方根  
Why term 99 is the first to cross the square root

**139 · ReversePeaks**  
反转重合数首次登顶的位置  
First peaks of reversal coincidences

**140 · StirlingCut**  
斯特林和的末位与最佳模数  
The last digit and the best modulus for a Stirling sum

**141 · NineReverse**  
哪些模数经得起九进制反转  
Which moduli survive base-nine reversal?

**142 · SternShift**  
斯特恩递推中相差四格的两个公式  
Two Stern formulas four places apart

**143 · CubePrefix**  
立方的二进制开头何时是自己  
When a cube begins with its own base

**144 · UnpairedSquares**  
恰有一个小约数的平方不整除原数  
When exactly one small divisor fails the square test

**145 · AlternatingFactors**  
交替取最小素因子会得到什么  
Alternating least prime factors

**146 · ClearBit**  
第一个空位和一整段连续的 1  
The first clear bit and a single run of ones

**147 · DecimalLimit**  
数位和为何止于 39  
Why the digit sum stops at 39

**148 · FixedResidue**  
末位为 6 背后的最强同余  
The strongest congruence behind a final 6

**149 · TableEdge**  
约数差分表的右边缘  
The right edge of divisor difference tables

**150 · SineBound**  
正弦递推缺少的第 25 步  
The missing step of size 25

**151 · SineFraction**  
连分式何时超过正弦递推  
When the continued fraction overtakes the sine recurrence

**152 · BernoulliTurn**  
伯努利数部分和从何时交替变号  
When Bernoulli partial sums begin to alternate

**153 · BinomialOrbit**  
五条二项式变换序列的周期  
Periods of five binomial-transform sequences

**154 · OctagonEdge**  
连续三个八边形数的和  
A sum of three consecutive octagonal numbers

**155 · CompositeWalk**  
贪心地沿公共合数因子前进，会漏掉谁  
Does the greedy composite-factor walk miss anything?

**156 · RulerProduct**  
无穷乘积中藏着一把二进制尺  
A binary ruler in an infinite product

**157 · TrianglePrefix**  
三角数跳过的第一个前缀  
The first prefix skipped by triangular numbers

**158 · OddPrefix**  
奇数位三角数的取整边界  
Rounding at the boundary for odd-length triangular numbers

**159 · EntropyOrder**  
对称对数函数的偶阶导数  
Even derivatives of a symmetric logarithmic function

**160 · BalanceMoment**  
不用排列搜索的最小平衡数  
The least balanced numeral without a permutation search

**161 · CornerCost**  
两个向上取整与最小半周长  
Two ceilings and a minimum semiperimeter

**162 · TailStride**  
误差减半，需要再取几项？  
How many more terms to halve the tolerance?

**163 · CosineStep**  
余弦门槛为何只跳四格或五格  
Why a cosine threshold moves by four or five

**164 · StripTransfer**  
四层路径的公共分母与三处分子修正  
One denominator and three numerator corrections for strip paths

**165 · FactorialLayers**  
下降阶乘让对角线自动截断  
Falling factorials truncate the diagonal

**166 · RadixRows**  
每一列从出现时就已稳定  
Every column is stable from its first appearance

**167 · LogPairs**  
对数取整之和为何多出一排  
The extra row in a sum of floored logarithms

**168 · MarkedRow**  
两种选取顺序，还原整行杨辉三角  
Two orders of choice recover a Pascal row

**169 · LuneDrift**  
月牙面积比取整后，差分为何不成周期  
Why the rounded area ratio has aperiodic differences

**170 · LastDigit**  
一个超几何和的末位何时为 9  
When does a hypergeometric sum end in nine?

**171 · UrnBalance**  
随机移球，平均多久两箱平衡  
How long until the two bins balance?

**172 · SquareWeight**  
一个数和它的平方，二进制里共有多少个 1  
Counting the ones in a number and its square

**173 · DenseSquares**  
平方数里有很多个 1，需要多少个 0  
How many zeros suffice for a square with many ones?

**174 · Orthic**  
垂足三角形漏掉的面积 83160  
The missing orthic area 83160

**175 · CenterGap**  
两心相距整数，三边却各不相同  
Scalene triangles with an integral distance between centers

**176 · TwinRadii**  
两心距离是素数时，为什么它整除两腰？  
Why does a prime distance between centers divide both equal sides?

**177 · PrimeCenters**  
素数两心距迫使三角形等腰  
A prime distance between centers forces equal sides

**178 · AreaFortyEight**  
为什么面积总是 48 的倍数？  
Why is the area always a multiple of 48?

**179 · FactorialGap**  
一个阶乘素数给出无穷多个反例  
One factorial prime gives infinitely many counterexamples

**180 · SparseTotient**  
有无穷多项，占比却趋于零  
Infinitely many terms of density zero

**181 · IncentralThirds**  
整数面积留下的三分之一  
The missing third in an incentral triangle

**182 · HarmonicWindow**  
每个正整数恰好出现一次或两次  
Each positive integer appears once or twice

**183 · PolynomialBlocks**  
多项式分段的调和平均数为何满足递推  
Why floors of harmonic means on polynomial blocks satisfy a recurrence

**184 · MidpointBlocks**  
从区间中点读出三条递推  
Three recurrences from the midpoint of a block

**185 · LandauSteps**  
每个大素数都要单独走一步  
Each large prime needs a step of its own

**186 · HannaParity**  
分母走完两步，奇偶性就定了  
Two steps determine the parity

**187 · BalaRoots**  
四个系数排除全实根  
Four coefficients rule out all-real roots

**188 · BalaLimits**  
非实根出现以后，正实根仍逐个收敛  
Positive roots still converge after nonreal roots appear

**189 · CrankEdge**  
分拆三角形何时稳定？前一行缺了什么？  
When does the partition triangle stabilize, and what is missing one row earlier?

**190 · HexVisibility**  
沿六边形螺旋向外走，能看见多少旧点？  
How many earlier points are visible on a hexagonal spiral?

**191 · KleinCrossing**  
一条还是两条扭转边？分界恰在第 16 列  
One twist edge or two? The change occurs at 16 columns

**192 · TriangleWindow**  
指定三角形个数，最多再添一个顶点  
One extra vertex suffices for any triangle count

**193 · TriangleSpectrum**  
哪些三角形个数能在给定顶点数上实现？  
Which triangle counts are possible on n vertices?

**194 · FirstMissing**  
从零数起，第一个缺失的三角形数  
The first missing triangle count

**195 · KrewerasDiagonal**  
只差最后一个字母的两条对角线  
Two diagonals separated by a single letter

**196 · OrbitGap**  
合流之前，轨道能多久不跌破下界？  
How long can an orbit avoid a dip before merging?

**197 · FibonacciOffsets**  
斐波那契词的最后一个新片段  
The last new factor of the Fibonacci word

**198 · GoldenPredecessor**  
删去末项，找到上一个更小值  
Delete the last summand to find the previous smaller value

**199 · CornerLegs**  
两条短边解释模六现象  
Two short legs explain a residue modulo six

**200 · BalancedDistricts**  
均衡分区中，四分之一之外还要多少票？  
How many votes above a quarter suffice in balanced districts?

**201 · EvenDistricts**  
为什么 342 是最后一次？  
Why does the sequence stop at 342?

**202 · OneStepCompositions**  
少算的第一步  
The missing first step

**203 · PentagonalRows**  
整行相加，中间的乘积全消了  
A row of telescoping products

**204 · DistinctArcs**  
为什么不交叉划分有两个短周期？  
Why do noncrossing partitions have two short periods?

**205 · ChapotonBinomials**  
多边形剖分数里的一个因子 2  
A factor of two in polygon dissection numbers

**206 · JacobsthalSwaps**  
为什么这个排列只跳雅各布斯塔尔数？  
Why are all the jumps Jacobsthal numbers?

**207 · MayBlocks**  
把最后一项移到最前面  
Move the last entry to the front

**208 · MartinsGrowth**  
重复加法里的黄金比  
The golden ratio in repeated addition

**209 · MartinsAsymptotic**  
重复加法的首项常数  
The leading constant in repeated addition

**210 · BalaPeriod**  
周期从哪一项开始？  
Where does periodicity begin?

**211 · BalaOnset**  
周期对了，起点差一位  
The right period, one index too early

**212 · RectangleRanks**  
分块求和后，谁排在前面？  
Which rectangle comes first?

**213 · SkewSiblings**  
只改一位，找到兄弟节点  
One digit finds a sibling

**214 · MexRows**  
两次相遇之间，恰好缺了谁？  
What is missing between two visits?

**215 · LandingShells**  
恰好要飞几步才能着陆？  
How many states are exactly n steps from landing?

**216 · SafeLanding**  
最短路线会穿过地面吗？  
Can a shortest route go underground?

**217 · CardCycles**  
删掉一种颜色，周期恰好减半  
Erase one color and halve the period

**218 · ThetaBlocks**  
平方幂级数中的四项一组  
Blocks of four in two square-power series

**219 · GreedyRays**  
贪心排列为何分成两条直线  
Why a greedy permutation follows two rays

**220 · StaircaseBalance**  
一个不动点换来一行阶梯  
A fixed point adds a staircase row

**221 · HarmonicRuns**  
为什么分母只跳 26 或 28  
Why the denominators jump by 26 or 28

**222 · TernarySigns**  
两个逆编号的差，只需翻转符号  
A difference of inverse indices flips signs

**223 · IntervalPartitions**  
连续段能凑齐哪些整数  
When consecutive sums cover every integer

**224 · CondensationLimit**  
分拆合并表的极限行  
The limiting row of the partition condensation table

**225 · PrismCycles**  
一串三角形里有多少条环  
Counting cycles in a chain of triangles

**226 · DiagonalPathRatio**  
三维路径的增长率为何接近 30  
Why the growth ratio of three-dimensional paths is near 30

**227 · LadderPaths**  
两行格子上，路径在哪一步走不动  
When a path gets stuck on a two-row grid

**228 · LadderEndpoints**  
两行路径的起点公式差在哪里  
An indexing correction for paths on a two-row grid

**229 · ThreeRowPaths**  
三行格子上的折返路径  
When a path turns back on a three-row grid

**230 · ThreeRowStarts**  
三行棋盘的递推该回看哪个起点  
Which starting vertex belongs in the recurrence

**231 · StripShapes**  
旋转去重后，递推为何总差四  
Why the rotation recurrence misses by four

**232 · LadderShapes**  
只有三点拐角会合并  
Only the three-vertex corners merge

**233 · OmegaMaximum**  
重数链总分的五个空位  
Five gaps in the maximum multiplicity score

**234 · SignedGaps**  
能跳六步，为什么偏偏不能跳五步？  
Why a complement can jump six but never five

**235 · FloorDescent**  
为什么七个数不能连续选中  
Why seven consecutive selections are impossible

**236 · TriangleReturns**  
三角数旁的二幂间隔  
Power-of-two returns beside triangular numbers

**237 · RarestPairs**  
两个栏目，同一个首次出现的顺序  
Two columns, one order of first appearances

**238 · ReflectedCoefficients**  
把权重倒过来，商就是奇数  
A reflection that forces an odd quotient

**239 · TriangleRays**  
勾股树上，哪一个三角形面积最大？  
Which triangle in a row has the largest area?

**240 · DivisorDelay**  
看似指数增长，实际指数率为零  
An apparent exponential with growth rate zero

**241 · PascalGrid**  
三进制里的方格图案  
A grid hidden in ternary digits

**242 · ReservedSums**  
给缺席的数字留一个位置  
Reserving a place for every missing number

**243 · RemainderLines**  
余数折线到底有几段？  
How many pieces does the remainder graph need?

**244 · OptionalColumns**  
三角表的左端为什么数上三角矩阵  
Why a triangle counts triangular matrices

**245 · AndFixed**  
二进制贪心排列的不动点  
Fixed points of a greedy binary permutation

**246 · ShortRuns**  
每段删掉一项，增长常数会变吗  
Does trimming every run change the growth constant?

**247 · PartitionStays**  
反转分拆后，哪些位置还相同  
Which entries survive reversal?

**248 · DigitSwap**  
把三个计数拼起来，最后只剩一次交换  
Three digit counts reduce to a swap

**249 · SevenMirrors**  
两位数码决定一个七位回文  
Two digits determine a seven-digit palindrome

**250 · FourMaximum**  
四个平方，底数之和能有多大  
The largest sum of four roots

**251 · GreedyReflections**  
沿等差数列反射，找出每个值的全部位置  
Reflecting along progressions locates every occurrence
