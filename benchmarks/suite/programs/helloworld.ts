declare const process: { argv: string[] };

if (process.argv.length > 2) {
    console.log(`Hello world ${process.argv[2]}!`);
} else {
    console.log("Hello world QwQ!");
}
