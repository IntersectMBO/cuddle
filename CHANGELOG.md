# Changelog for `cuddle`

## 1.10.0.0

* Add `Codec.CBOR.Cuddle.Interval`
* Add `TermGenerator` and `GenConstraint` so that custom generators can handle control operators
* Add `simpleGen`, `deferGen`, `bindGen`, `constrain` and `showConstraint`
* Change `generatorL` to hold a function that modifies the default generator
* Add `withGenerator`, `withOverrideGenerator` and `withOverrideCBORGen`
* Remove `TwiddleConfig`, `TwiddlePolicy`, `gcTwiddle`, `twiddleUniform`, `twiddleAll`, `twiddleNothing`, `withTwiddle`, `disableTwiddle`, `isDefiniteAllowed` and `isIndefiniteAllowed`
* Change `GenConfig` to a newtype holding only the CDDL root
* Deprecate the `--no-twiddle` flag of `cuddle gen`
* Add `genTerm`, `genBytes`, `genText`, `genInteger`, `genNBytes` and `genNBytesText`
* Add `antiFromInterval`, `antiRangeInInterval` and `antiRangeInSubinterval`
* Add `resolveExt` to `MonadCddl`
* Add `evalDouble`, `evalInteger`, `evalArray`, `evalInterval` and `fitsInBytes`
* Add `bytesToUnsigned` and `unsignedToBytes`
* Support ranges in `.size` on integers in the generator
* Rename `Codec.CBOR.Cuddle.CBOR.Gen` to `Codec.CBOR.Cuddle.CBOR.Generator`
* Merge `Codec.CBOR.Cuddle.CBOR.Validator.Trace` into `Codec.CBOR.Cuddle.CDDL.Custom.Validator`
* Replace `Codec.CBOR.Cuddle.CDDL.CTreePhase` with `Codec.CBOR.Cuddle.CDDL.Phase`
* Move `HuddleStage`, `MonoSimplePhase` and `showSimple` to `Codec.CBOR.Cuddle.CDDL.Phase`
* Move `CommentRender` from `Codec.CBOR.Cuddle.Pretty` to `Codec.CBOR.Cuddle.Comments`
* Move `mapCDDLDropExt` from `Codec.CBOR.Cuddle.IndexMappable` to `Codec.CBOR.Cuddle.CDDL`
* Remove `IsValidationTrace`, `traceValidity` and `CustomValidatorResult`
* Export `validateTerm` and `nestContainer`
* Add `prettyCommentNoBreak` and `prettyCommentNoBreakWS`
* Change `validatorL` to hold a function that modifies the default validator
* Add `withOverrideValidator`
* Change `TermValidator` to take a `Term` instead of a `RuleTerm`
* Add `validateAgainstRule` and `validateAgainstRuleM`
* Replace `Validator` with the block-indexed `ValidatorT`; `Validator` is now `ValidatorT TermBlock`
* Add `StepTrace` and index `ValidationTrace` by `Block`
* Replace `ListValidationTrace` and `MapValidationTrace` with `ValidationTrace ListBlock` and `ValidationTrace MapBlock`
* Remove `validateAgainst`
* Change `validateCBOR` to return `Evidenced (StepTrace TermBlock)`
* Change `runValidator` to take a `ValidateEnv` and return `Evidenced (StepTrace b)`
* Add `accept`, `reject`, `failWith`, `controlVerdict`, `runBlock`, `element`, `entry`, `withArray`, `withMap`, `withTag`, `withChoice`, `withRef`, `withCborControl` and `withCborseqControl`
* Add `fromEither`, `isInvalid` and `prettyStepTrace`
* Export `validateAssocMap` and `validateNoDuplicates`
* Add `getRoot` to `MonadCddl`
* Add `evalBool`, `evalText` and `evalBytes`
* Add `LengthEncoding`
* Validate arrays with RFC 8610 PEG semantics: occurrence indicators match greedily without backtracking
* Support ranges in `.size` on integers in the validator

## 1.9.0.0

* Export `twiddleArray`, `twiddleMap`, `twiddleText` and `twiddleBytes`
* Add `TwiddleConfig` for setting a `TwiddlePolicy` for bytes, arrays, text and maps separately
* Add `TwiddlePolicy` with `DefiniteOnly`, `IndefiniteOnly` and `DefiniteAndIndefinite`
* Change `gcTwiddle` from `Bool` to `TwiddleConfig`
* Add `twiddleUniform`, `twiddleAll`, `twiddleNothing` and `withTwiddle`
* Add `isDefiniteAllowed` and `isIndefiniteAllowed`
* Remove `enableTwiddle`
* Change `CTMap` to use a `Set` of pairs instead of `Map`

## 1.8.1.0

* Fix map generator so that it does not generate duplicate keys
* Add `MapValidationDuplicateKeys`; validator now checks for duplicate elements
* Add `Codec.CBOR.Cuddle.CBOR.Canonical`
* Fix list validation of occurrence indicators inside a group referenced from an array

## 1.8.0.0

* Change `validateCBOR` return type to `Either ValidateCBORError (Evidenced ValidationTrace)`
* Remove `ToExpr` instances from all types
* Rename `MonoSimple` to `MonoSimplePhase`
* Remove `GenSimple` and `ValidatorPhaseSimple`; use `MonoSimplePhase` instead
* Unify `showSimple` into a single polymorphic helper in `Codec.CBOR.Cuddle.CDDL.Resolve`
* Export `IsChoosable (toChoice)`
* Add `choiceFromList` to fold a `NonEmpty` list into a `Choice` using `(/)`

## 1.7.0.0

* Rename `WrappedTerm` to `RuleTerm`
* Rename `RuleTerm` constructors:
  * `S` -> `SingleTerm`
  * `G` -> `GroupTerm`
  * `P` -> `PairTerm`
* Split `Codec.CBOR.Cuddle.CDDL.CBORGenerator` into:
  * `Codec.CBOR.Cuddle.CDDL.Custom.Generator`
  * `Codec.CBOR.Cuddle.CDDL.Custom.Validator`
  * `Codec.CBOR.Cuddle.CDDL.Custom.Core`
* Fix `--no-twiddle` argument
* Add autocompletion hints
* Add footer, improve output format failure message
* Make `(//-)` prefix each comment line with a leading space and change its fixity from `infixr 0` to `infixl 1`
* Hide the `Comment` constructor; use `toComment` or `commentLine` smart constructors instead
* Add `appendComment` for raw comment concatenation in parser combinators
* Export `GRef` constructor
* Custom generators and validators on generic rules can now refer to their
  generic argument: looking up a `GRef` resolves to the type bound at the
  enclosing rule
* Add `generateFromGRef`
* Add `validateFromName` and `validateFromGRef`
* Move `GRef` to `Codec.CBOR.Cuddle.CDDL`
* Add `MonadCddl`
* `runCBORValidator` now takes `CTreeRoot ValidatorPhase` instead of `ValidateEnv`
* Split `GenEnv` into a user-supplied `GenConfig` and a runtime `GenEnv`. `runCBORGen` now takes a `GenConfig`.
* Rename `ValidatorStage` to `ValidatorPhase`

## 1.6.0.0

* Remove `example` executable
* Make generator omit tags when zapped
* Add `renderCDDL` for pretty printing CDDL with trailing whitespace removal
* Fix CDDL pretty printing: remove spurious blank lines after commented fields, never break generic arguments across lines
* Fix prettyprinter adding an extra space at the start of comments

## 1.5.0.0

* Fix custom validators not running when reached via type-specific validators
* Replace `TerminalRule (Maybe ControlInfo)` with `TerminalRule` and a new `ControlTrace` constructor
* Fix `InvalidTag` trace showing the bad tag as the expected value

## 1.4.0.0

* Changed `generateFromName` to return a `CBORGen` instead of `AntiGen`
* Add `no-twiddle` option

## 1.3.0.0

* Replace `Int` progress measure with lexicographic `Progress` type for more accurate trace comparison
* Rewrite map generation to produce unique keys
* Add `withTwiddle`
* `generateFromName` now enables twiddling by default (`geTwiddle = True`), which can change the shape of generated terms (e.g. `TBytes` vs `TBytesI`, `TList` vs `TListI`)
* Replace `CBORGenerator` with `CBORGen`
* Add `withCBORGen`
* Deprecate `withGenerator` and `withAntiGen`

## 1.2.0.0

* Add `Pretty` instance for `PTerm`
* Replace `ValidationResult` with `Evidenced ValidationTrace`
* Move `ValidatorStageSimple` and `showSimple` to `Codec.CBOR.Cuddle.CBOR.Validator.Trace`
* Add `Codec.CBOR.Cuddle.CBOR.Validator.Trace`
* Add `--no-fold-valid` and `--format` options to `validate-cbor`
* Changed `--rule` to a required argument in the `validate-cbor` subcommand
* Export `Type0`
* Removed `Codec.CBOR.Cuddle.Huddle.HuddleM`
* Add `format-cbor` subcommand
* Changed `--cbor` option of `validate` to a proper argument
* Added `binary` and `hex` output formats. Providing an output file argument to
  `gen` no longer affects the output format.
* Add `format-cbor` subcommand
* Changed `--cbor` option of `validate` to a proper argument
* Added `binary` and `hex` output formats. Providing an output file argument to
  `gen` no longer affects the output format.
* Add `seed` and `size` options to `generate` subcommand
* Replace `generateCBORTerm` with `generateFromName`
* Remove `generateCBORTerm'`
* Change the type of `withGenerator` and `CBORGenerator`
* Change `--rule` option of `gen` to an argument
* Add `withValidator`
* Add `showSimple`, `ValidatorStageSimple`
* Add `CBORValidator`, `CustomValidatorResult`, `HasValidator`
* Add custom validator field to `XRule CTreePhase`
* Added index type parameter to `CDDLResult`, `CBORTermResult`, `AMatchedItem`, `ANonMatchedItem`
* Remove `CDDL` and `Rule` type synonyms from `Codec.CBOR.Cuddle.CBOR.Validator`
* Remove `CBORTermResult`, `CDDLResult`, `AMatchedItem`, `ANonMatchedItem`, `CustomValidatorResult`
* Add `--negative` option to `gen` for generating negative examples
* `CBORGenerator` now uses `AntiGen` instead of `Gen`
* Add `withAntiGen`
* Add `GenPhase`
* Add `MonoSimple`

## 1.1.1.0

* Removed traces from `Codec.CBOR.Cuddle.CBOR.Validator`
* Add `isCBORTermResultValid`
* Add `Eq` instance to `XTerm ValidatorStage`, `XXCTree ValidatorStage` and `CBORTermResult`

## 1.1.0.0

* Change the type of field of `T2Group` to `GroupDef`
* Remove `Named` from exports
* Changed `T2Ref` to take a `Rule` instead of `Named Type0`
* Add `GroupDef`, `HIGroup` constructor now expects a `GroupDef` instead of `Named Group`
* Changed the following type synonyms to proper datatypes:
  - `GRuleDef`
  - `GRuleCall`
* Removed `Codec.CBOR.Cuddle.Huddle.Optics`
* Changed the `comment` to take a `Comment` argument instead of `Text`
* Changed the following functions to take a `Name` instead of `Text`:
  - `(=:=)`
  - `(=:~)`
  - `(=::=)`
  - `unsafeIncludeFromHuddle`
* Changed the type of `name` field in `Named` to `Name`
* Remove the description field from `Named`
* Renamed the `name` field to `unName` in `Name`
* Add `HasName`
* Add `bool` to `Huddle` module
* Removed most `Show` instances from `Huddle` as they were unlawful
* Added `ctrTerm` and `ctrResult` field accessors to `CBORTermResult`
* Add `ValidatorStage`
* Remove `validateCBOR'`, copied its implementation to `validateCBOR`
* Add extra information field to `UnapplicableRule`
* Implement `IndexMappable` instance for
  - `HuddleStage` to `CTreePhase`
  - `HuddleStage` to `PrettyStage`
* Change the order of fields in `GroupEntry`; the extension field is now the last field
* Add `IndexMappable` to help with traversing `CDDL` trees
* Add an index type parameter to all `CDDL` terms
* Remove `Codec.CBOR.Cuddle.CDDL.Prelude`
* Replace `cddlPrelude` with `cddlPostlude`, `prependPrelude` with `appendPostlude`
* Move `PTerm` to `Codec.CBOR.Cuddle.CDDL.CTree`
* Remove `CTreeRoot'`
* Changed the type in `CTreeRoot` to a map of resolved `CTree`s
* Changed the type of the first argument for `generateCBORTerm` and
  `generateCBORTerm'` to `CTreeRoot`
* Removed all exports in `Codec.CBOR.Cuddle.CBOR.Validator` except for
  `validateCBOR`, `validateCBOR'`, `CBORTermResult` and `CDDLResult`

## 1.0.0.0

* First official release to Hackage
* Added one more parameter to `BindingEnv`

## 0.5.0.0

* Implement a validator for CBOR terms.

## 0.4.0.0

* Rewrote the prettyprinter to make the output more human-readable.
* Added `collectFromInit` to make it possible to specify the order of
  definitions manually. `collectFrom` and `collectFromInit` now expect
  `HuddleItem`s in their arguments
* More Huddle terms now accept comments (e.g. `ArrayEntry`, `ArrayChoice`)
* Parser now preserves most comments.

## 0.3.6.0

* Support having keys in group entries. This is needed when using a group to
  define a map, or when wishing to include keys in for-use-in-array groups for
  documentation purposes. This may introduce problems with existing specifications
  where some type hints (using 'a') are needed to properly type entries in groups,
  where previously they were unambiguous.

  Note that it is not yet supported to use a group inside a map, where the
  issue of merging keys arises.

## O.3.5.0

* Add support for constraints on references and generic references.
* Add support for using references as range bounds. Note that this breaks
  backwards compatibility - because the range arguments are now more generic,
  additional hints are required to type literal numerics correctly. Typically
  this is most easily fixed by adding a call `int` for any numeric literals in
  ranges. An example is shown in `example/Conway.hs`

## 0.3.3.0

* Introduce HuddleM, another way to define a Huddle spec. This allows total
  control over the order that items are presented in the CDDL, at the cost
  of making it somewhat harder to re-use items (they need to be returned from
  the monad).

## 0.3.2.0

* Leading rather than trailing commas in the pretty printer.

## 0.3.1.0

* `collectFrom` now adds a first definition in the generated Huddle referencing
  the top level elements, to be compatible with the CDDL spec.

## 0.3.0.1

* Improvements in the pretty printer - various groups should be formatted more
  cleanly

## 0.3.0.0

* Rationalise the choice operators. Drop (//) and provide detailed comments
  explaining the use of (/).

## 0.1.0.0

* First version. Released on an unsuspecting world.

